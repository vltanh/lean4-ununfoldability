// Run with node scripts/check_counterexamples.mjs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";

const html = readFileSync(new URL("../docs/counterexamples.html", import.meta.url), "utf8");
const source = html.match(/<script id="geometry">([\s\S]*?)<\/script>/)[1];
const { edge, vertex, convexFaced, geometric, vertexChain, development, projected,
        triangles, area, overlaps } = runInNewContext(source + `
  ({edge,vertex,convexFaced,geometric,vertexChain,development,projected,
    triangles,area,overlaps})`);

const distance = (a,b) => Math.hypot(...a.map((x,i) => x-b[i]));
const near = (a,b) => assert.ok(Math.abs(a-b) < 1e-9, `Expected ${b}, got ${a}`);
function point(faces,name,id) {
  const f = faces.find(f => f.name === name);
  return f.points[f.ids.indexOf(id)];
}

function checkLengths({ids,points},vertices) {
  ids.forEach((a,i) => ids.forEach((b,j) => {
    near(distance(points[i],points[j]),distance(vertices[a],vertices[b]));
  }));
}

function check(model,expectedAreas) {
  const develop = development(model);
  const flat = projected(develop(1),model.plane);
  for (let step=0; step<=100; ++step) {
    const faces = develop(step/100);
    for (const [i,f] of faces.entries()) {
      if (step>0) assert.deepEqual(f.labels,flat[i].labels);
      else assert.doesNotMatch((f.labels || []).join(""),/[′″]/);
      checkLengths(f,model.vertices);
      const parent = model.parents[f.name];
      f.ids.forEach((a,i) => {
        if (!parent || !model.cycles[parent].includes(a)) return;
        if (f.name === "R2" && a === "X2") return;
        near(distance(f.points[i],point(faces,parent,a)),0);
      });
    }
  }
  for (const face of flat) {
    for (const p of face.points) near(p[2],0);
    const pieces = triangles(face);
    for (const p of pieces) {
      // At screen precision, some nearby vertices of the caps coincide.
      if (model===geometric && new Set(p.map(v => v.join(","))).size<3) near(area(p),0);
      else assert.ok(area(p)>0);
    }
    near(pieces.reduce((s,p) => s+area(p),0),area(face.points));
  }
  const sums = {};
  for (const {pair,points} of overlaps(flat)) {
    const key = pair.join("/");
    sums[key] = (sums[key] || 0) + area(points);
  }
  assert.deepEqual(Object.keys(sums).sort(),Object.keys(expectedAreas).sort());
  for (const [pair,value] of Object.entries(expectedAreas)) near(sums[pair],value);
  return flat;
}

// Reference areas in the manuscript's integer units, from whole-polygon clipping.
const pyramid = check(edge,{"ABCD/PBC":1.327691723982, "PBC/PDA":1.651288479740});
const surface = check(vertex,{"Q1/R2":1.643456093871});
const joined = check(convexFaced,{
  "F0/F1":5.161360573793, "F0/F2":2.544255830432,
  "F1/F7":1.484651726884, "F2/F7":2.546503456142
});

// Development across AB and PB in the pyramid proof.
const s = Math.sqrt(10), t = Math.sqrt(397);
near(distance(point(pyramid,"PBC","P"),[37,-s,0]),0);
near(distance(point(pyramid,"PBC","C"),[(468+s*t)/14,(11*s+2*t)/14,0]),0);
const witness = overlaps(pyramid).find(r => r.pair.includes("ABCD")).points;
witness.forEach(([x,y],i) => {
  const [u,v] = witness[(i+1)%witness.length];
  assert.ok((u-x)*(2-y) - (v-y)*(37-x) > 0, "R must lie strictly inside the overlap");
});

// The Y₁ hinge at φ = arctan(1/4), undoing the proof chart's √2 scale.
const d = Math.sqrt(34);
near(distance(point(surface,"Q1","Y1"),[0,0,0]),0);
near(distance(point(surface,"R2","Y3"),[-16/d,4/d,0]),0);
near(distance(point(surface,"R2","X2"),[-16/d,-30/d,0]),0);

// Check strict convexity and the connected corner sector at vertex 4.
let sector = 0;
for (const {name,ids,points} of joined) {
  points.forEach((p,i) => {
    const a = points.at(i-1), b = points[(i+1)%points.length];
    assert.ok(area([a,p,b])>0, `Nonconvex corner on ${name}`);
    if (ids[i] !== "4" || !["F0","F3","F1"].includes(name)) return;
    near(distance(p,[0,0,0]),0);
    const u = distance(a,p), v = distance(p,b);
    sector += Math.acos((u*u+v*v-distance(a,b)**2)/(2*u*v));
  });
}
assert.equal((sector*180/Math.PI).toFixed(1),"416.7");

function copies(id) {
  return [...new Set(joined.filter(f => f.ids.includes(id)).map(f => f.labels[f.ids.indexOf(id)]))];
}
assert.deepEqual(copies("4"),["4"]);
assert.deepEqual(copies("5"),["5","5′"]);
assert.deepEqual(copies("6"),["6","6′","6″"]);

// Consecutive strips touch only at the specified original vertex.
const chain = vertexChain();
assert.deepEqual(Array.from(chain,f => f.name).sort(),Object.keys(convexFaced.cycles).sort());
assert.equal(chain.map(f => f.exit).join(""),"0524163");
assert.equal(overlaps(chain).length,0);
for (const [i,f] of chain.entries()) {
  checkLengths(f,convexFaced.vertices);
  assert.ok(area(f.points)>0);
  if (!f.exit) continue;
  const next = chain[i+1], hinge = point(chain,f.name,f.exit);
  near(distance(hinge,point(chain,next.name,f.exit)),0);
  f.ids.forEach((id,j) => assert.ok(id===f.exit || f.points[j][0]<hinge[0]));
  next.ids.forEach((id,j) => assert.ok(id===f.exit || next.points[j][0]>hinge[0]));
}

// The dual tree uses original polygon edges, including edges below display precision.
assert.equal(geometric.vertices.length,70);
assert.equal(geometric.cycles.length,88);
assert.equal(Object.keys(geometric.parents).length,87);
const sides = new Set();
for (const [i,cycle] of geometric.cycles.entries()) {
  const parent = geometric.parents[i];
  if (i!==0) {
    const shared = cycle.filter(id => geometric.cycles[parent].includes(id));
    assert.equal(shared.length,2);
    assert.ok(cycle.some((v,j) => shared.includes(v) && shared.includes(cycle.at(j-1))));
    let root = String(i), depth = 0;
    while (root!=="0") {
      root = geometric.parents[root];
      assert.ok(++depth<geometric.cycles.length);
    }
  }
  cycle.forEach((v,j) => {
    const key = [cycle.at(j-1),v].join("/");
    assert.ok(!sides.has(key));
    sides.add(key);
  });
}
assert.equal(sides.size,2*156);
for (const key of sides) assert.ok(sides.has(key.split("/").reverse().join("/")));

// Independent planar placement from the rational solid's edge lengths at 420-digit precision.
check(geometric,{"0/3":1.8158458154463807});

module

public import Ununfoldability.Geometry

@[expose] public section

/-!
# From free rigid face placements to the canonical development

The hypotheses in `IsRigidTreeNet` specify squared edge lengths, gluing, and
strict sides. They do not assume the radical coordinate formula. Geometric
uniqueness of each third vertex and induction from the fixed root establish
that every such net is the canonical development. This is the direction
needed to transfer the finite overlap certificate to arbitrary rigid tree
placements in the stated geometric model.

This is uncompiled Lean source; no elaboration or kernel check was run.
-/

namespace Ununfoldability

/-- A freely specified rigid child face agrees with the explicit outward
hinge placement, including the irrelevant zero coordinates outside the face. -/
theorem rigidTreeNet_face_eq_extend {r : ℝ} (hr : 0 < r)
    {p : Parents} {net : Face → Placement} (hn : IsRigidTreeNet r p net)
    (f : Face) (hf : f ≠ 0) :
    net f = extendFace r (parent p f) f (net (parent p f)) := by
  let pf := parent p f
  let h := hinge pf f
  rcases hn.2 f hf with ⟨ha, hb, hab, hac, hbc, hs, hz⟩
  have hthird : net f h.2.2 = childPoint r pf f (net pf) := by
    apply EuclideanBridge.childPoint_unique hr pf f (net pf) (net f h.2.2)
    · simpa only [ha, hb] using hab
    · simpa only [ha] using hac
    · simpa only [hb] using hbc
    · simpa only [ha, hb] using hs
  funext v
  change net f v =
    if v = h.1 then net pf h.1
    else if v = h.2.1 then net pf h.2.1
    else if v = h.2.2 then childPoint r pf f (net pf)
    else (0, 0)
  split_ifs with hva hvb hvc
  · simpa only [hva] using ha
  · simpa only [hvb] using hb
  · simpa only [hvc] using hthird
  · exact hz v hva hvb hvc

/-- Once the root has been reached, the recursive development determines the
entire face placement. The induction is on distance to the root, not on the
arbitrary numerical names of faces. -/
theorem rigidTreeNet_eq_develop_of_reaches_root {r : ℝ} (hr : 0 < r)
    {p : Parents} {net : Face → Placement} (hn : IsRigidTreeNet r p net) :
    ∀ n : ℕ, ∀ f : Face, (parent p)^[n] f = 0 →
      net f = develop r p n f := by
  intro n
  induction n with
  | zero =>
      intro f hf
      change f = 0 at hf
      subst f
      simpa only [develop_root] using hn.1
  | succ n ih =>
      intro f hreach
      by_cases hf : f = 0
      · subst f
        simpa only [develop_root] using hn.1
      · have hp : (parent p)^[n] (parent p f) = 0 := by
          simpa only [Function.iterate_succ_apply] using hreach
        have hparent := ih (parent p f) hp
        calc
          net f = extendFace r (parent p f) f (net (parent p f)) :=
            rigidTreeNet_face_eq_extend hr hn f hf
          _ = extendFace r (parent p f) f (develop r p n (parent p f)) := by
            rw [hparent]
          _ = develop r p (n + 1) f := by
            simp only [develop, if_neg hf]

/-- Every free rigid tree net agrees with the four-step canonical development.
This theorem quantifies over all real vertex placements. -/
theorem rigidTreeNet_eq_develop {r : ℝ} (hr : 0 < r)
    {p : Parents} (hp : TreeValid p) {net : Face → Placement}
    (hn : IsRigidTreeNet r p net) : net = develop r p 4 := by
  funext f
  exact rigidTreeNet_eq_develop_of_reaches_root hr hn 4 f (hp.2 f)

/-- A nonoverlapping freely placed rigid tree net would yield a nonoverlapping
canonical net, so the finite tree certificate applies to it. -/
theorem rigidEdgeUnfoldable_implies_edgeUnfoldable {r : ℝ} (hr : 0 < r) :
    RigidEdgeUnfoldable r → EdgeUnfoldable r := by
  rintro ⟨p, hp, net, hn, hno⟩
  refine ⟨p, hp, ?_⟩
  have he := rigidTreeNet_eq_develop hr hp hn
  rw [he] at hno
  exact hno

theorem not_rigidEdgeUnfoldable_of_not_edgeUnfoldable {r : ℝ} (hr : 0 < r)
    (h : ¬ EdgeUnfoldable r) : ¬ RigidEdgeUnfoldable r := by
  intro hn
  exact h (rigidEdgeUnfoldable_implies_edgeUnfoldable hr hn)

end Ununfoldability

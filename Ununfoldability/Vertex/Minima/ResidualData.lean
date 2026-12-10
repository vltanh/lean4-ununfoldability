module

public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Ununfoldability.Vertex.Minima.ResidualWitness
public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-! Generated data; geometric premise labels remain explicit. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.ResidualData

/-- V9E14_002, conservative residual 0. -/
def residual00 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 2, 4], [0, 5, 6, 7], [1, 4, 5, 6], [1, 3, 8, 7, 6], [0, 5, 4, 2, 3, 8]], [(0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 1, 1, 2, 16]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨4, 1, 5⟩, [⟨0, 0, 7⟩, ⟨3, 7, 5⟩, ⟨4, 5, 1⟩, ⟨5, 1, 3⟩, ⟨6, 3, 2⟩, ⟨2, 2, 1⟩, ⟨1, 1, 2⟩]⟩]
  outcomes := [3] }

def residual00_rotations : VertexRotations := [[0, 3, 6], [1, 2, 4, 5], [1, 2, 6], [1, 5, 6], [2, 4, 6], [3, 4, 6], [3, 4, 5], [0, 3, 5], [0, 5, 6]]

theorem residual00_noncrossing :
    checkNoncrossingWitnesses residual00.incidence residual00_rotations
      ⟨residual00.trails ++ residual00.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual00_checked : checkResidualEntry residual00 = true := by decide +kernel

/-- V9E14_002, conservative residual 1. -/
def residual01 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 2, 4], [0, 5, 6, 7], [1, 4, 5, 6], [1, 3, 8, 7, 6], [0, 5, 4, 2, 3, 8]], [(0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 2, 0, 9, 30]
  trails := [[⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩], [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] }

def residual01_rotations : VertexRotations := [[0, 3, 6], [1, 2, 4, 5], [1, 2, 6], [1, 5, 6], [2, 4, 6], [3, 4, 6], [3, 4, 5], [0, 3, 5], [0, 5, 6]]

theorem residual01_noncrossing :
    checkNoncrossingWitnesses residual01.incidence residual01_rotations
      ⟨residual01.trails ++ residual01.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual01_checked : checkResidualEntry residual01 = true := by decide +kernel

/-- V9E14_003, conservative residual 0. -/
def residual02 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 6, 5, 14]
  trails := [[⟨0, 0, 6⟩, ⟨5, 6, 0⟩, ⟨1, 0, 7⟩, ⟨6, 7, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩], [⟨0, 0, 6⟩, ⟨5, 6, 0⟩, ⟨1, 0, 7⟩, ⟨6, 7, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩], [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨5, 0, 6⟩, ⟨6, 6, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩], [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨5, 0, 6⟩, ⟨6, 6, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩], [⟨0, 0, 6⟩, ⟨5, 6, 0⟩, ⟨1, 0, 7⟩, ⟨6, 7, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩], [⟨0, 0, 6⟩, ⟨5, 6, 0⟩, ⟨1, 0, 7⟩, ⟨6, 7, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [0, 0, 0, 0, 4, 5, 6, 7, 8, 9] }

def residual02_rotations : VertexRotations := [[0, 1, 4, 5], [3, 4, 6], [2, 3, 4], [2, 4, 5], [2, 3, 5], [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

theorem residual02_noncrossing :
    checkNoncrossingWitnesses residual02.incidence residual02_rotations
      ⟨residual02.trails ++ residual02.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual02_checked : checkResidualEntry residual02 = true := by decide +kernel

/-- V9E14_003, conservative residual 1. -/
def residual03 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 6, 6, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨6, 1, 7⟩, [⟨3, 1, 2⟩, ⟨2, 2, 4⟩, ⟨5, 4, 3⟩, ⟨4, 3, 1⟩, ⟨6, 1, 7⟩, ⟨1, 7, 0⟩, ⟨0, 0, 7⟩]⟩]
  outcomes := [3] }

def residual03_rotations : VertexRotations := [[0, 1, 4, 5], [3, 4, 6], [2, 3, 4], [2, 4, 5], [2, 3, 5], [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

theorem residual03_noncrossing :
    checkNoncrossingWitnesses residual03.incidence residual03_rotations
      ⟨residual03.trails ++ residual03.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual03_checked : checkResidualEntry residual03 = true := by decide +kernel

/-- V9E14_003, conservative residual 2. -/
def residual04 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 3, 5, 6, 13]
  trails := [[⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨4, 0, 8⟩, ⟨6, 8, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩], [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨4, 0, 8⟩, ⟨6, 8, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩], [⟨4, 0, 8⟩, ⟨1, 8, 0⟩, ⟨0, 0, 7⟩, ⟨6, 7, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩], [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨4, 0, 8⟩, ⟨6, 8, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩], [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨4, 0, 8⟩, ⟨6, 8, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩], [⟨4, 0, 8⟩, ⟨1, 8, 0⟩, ⟨0, 0, 7⟩, ⟨6, 7, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [0, 0, 0, 0, 4, 5, 6, 7, 8, 9] }

def residual04_rotations : VertexRotations := [[0, 1, 4, 5], [3, 4, 6], [2, 3, 4], [2, 4, 5], [2, 3, 5], [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

theorem residual04_noncrossing :
    checkNoncrossingWitnesses residual04.incidence residual04_rotations
      ⟨residual04.trails ++ residual04.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual04_checked : checkResidualEntry residual04 = true := by decide +kernel

/-- V9E14_003, conservative residual 3. -/
def residual05 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 3, 6, 6, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨6, 5, 7⟩, [⟨4, 1, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩, ⟨3, 4, 5⟩, ⟨6, 5, 7⟩, ⟨1, 7, 0⟩, ⟨0, 0, 7⟩]⟩]
  outcomes := [3] }

def residual05_rotations : VertexRotations := [[0, 1, 4, 5], [3, 4, 6], [2, 3, 4], [2, 4, 5], [2, 3, 5], [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

theorem residual05_noncrossing :
    checkNoncrossingWitnesses residual05.incidence residual05_rotations
      ⟨residual05.trails ++ residual05.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual05_checked : checkResidualEntry residual05 = true := by decide +kernel

/-- V9E14_003, conservative residual 4. -/
def residual06 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 4, 6, 6, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨6, 5, 7⟩, [⟨3, 1, 4⟩, ⟨2, 4, 2⟩, ⟨4, 2, 3⟩, ⟨5, 3, 5⟩, ⟨6, 5, 7⟩, ⟨1, 7, 0⟩, ⟨0, 0, 7⟩]⟩]
  outcomes := [3, 3, 3, 3] }

def residual06_rotations : VertexRotations := [[0, 1, 4, 5], [3, 4, 6], [2, 3, 4], [2, 4, 5], [2, 3, 5], [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

theorem residual06_noncrossing :
    checkNoncrossingWitnesses residual06.incidence residual06_rotations
      ⟨residual06.trails ++ residual06.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual06_checked : checkResidualEntry residual06 = true := by decide +kernel

/-- V9E14_004, conservative residual 0. -/
def residual07 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 5, 6], [1, 2, 4, 5], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 6, 6, 2]
  trails := []
  notch := ⟨[4, 5, 6], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2] }

def residual07_rotations : VertexRotations := [[0, 4, 5], [1, 3, 2, 6], [1, 3, 4], [1, 4, 6], [3, 4, 5], [2, 3, 5], [2, 5, 6], [0, 5, 6], [0, 4, 6]]

theorem residual07_noncrossing :
    checkNoncrossingWitnesses residual07.incidence residual07_rotations
      ⟨residual07.trails ++ residual07.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual07_checked : checkResidualEntry residual07 = true := by decide +kernel

/-- V9E14_004, conservative residual 1. -/
def residual08 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 5, 6], [1, 2, 4, 5], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 1, 6, 6, 2]
  trails := []
  notch := ⟨[4, 5, 6], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2] }

def residual08_rotations : VertexRotations := [[0, 4, 5], [1, 3, 2, 6], [1, 3, 4], [1, 4, 6], [3, 4, 5], [2, 3, 5], [2, 5, 6], [0, 5, 6], [0, 4, 6]]

theorem residual08_noncrossing :
    checkNoncrossingWitnesses residual08.incidence residual08_rotations
      ⟨residual08.trails ++ residual08.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual08_checked : checkResidualEntry residual08 = true := by decide +kernel

/-- V9E14_004, conservative residual 2. -/
def residual09 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 5, 6], [1, 2, 4, 5], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 2, 6, 6, 2]
  trails := []
  notch := ⟨[4, 5, 6], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2] }

def residual09_rotations : VertexRotations := [[0, 4, 5], [1, 3, 2, 6], [1, 3, 4], [1, 4, 6], [3, 4, 5], [2, 3, 5], [2, 5, 6], [0, 5, 6], [0, 4, 6]]

theorem residual09_noncrossing :
    checkNoncrossingWitnesses residual09.incidence residual09_rotations
      ⟨residual09.trails ++ residual09.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual09_checked : checkResidualEntry residual09 = true := by decide +kernel

/-- V9E14_004, conservative residual 3. -/
def residual10 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 5, 6], [1, 2, 4, 5], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 3, 6, 6, 2]
  trails := []
  notch := ⟨[4, 5, 6], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2] }

def residual10_rotations : VertexRotations := [[0, 4, 5], [1, 3, 2, 6], [1, 3, 4], [1, 4, 6], [3, 4, 5], [2, 3, 5], [2, 5, 6], [0, 5, 6], [0, 4, 6]]

theorem residual10_noncrossing :
    checkNoncrossingWitnesses residual10.incidence residual10_rotations
      ⟨residual10.trails ++ residual10.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual10_checked : checkResidualEntry residual10 = true := by decide +kernel

/-- V9E14_004, conservative residual 4. -/
def residual11 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 5, 6], [1, 2, 4, 5], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 4, 6, 6, 2]
  trails := []
  notch := ⟨[4, 5, 6], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2, 2, 2, 2] }

def residual11_rotations : VertexRotations := [[0, 4, 5], [1, 3, 2, 6], [1, 3, 4], [1, 4, 6], [3, 4, 5], [2, 3, 5], [2, 5, 6], [0, 5, 6], [0, 4, 6]]

theorem residual11_noncrossing :
    checkNoncrossingWitnesses residual11.incidence residual11_rotations
      ⟨residual11.trails ++ residual11.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual11_checked : checkResidualEntry residual11 = true := by decide +kernel

/-- V9E14_005, conservative residual 0. -/
def residual12 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 1, 2, 0, 3, 3]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1] }

def residual12_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual12_noncrossing :
    checkNoncrossingWitnesses residual12.incidence residual12_rotations
      ⟨residual12.trails ++ residual12.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual12_checked : checkResidualEntry residual12 = true := by decide +kernel

/-- V9E14_005, conservative residual 1. -/
def residual13 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 1, 2, 0, 3, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1] }

def residual13_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual13_noncrossing :
    checkNoncrossingWitnesses residual13.incidence residual13_rotations
      ⟨residual13.trails ++ residual13.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual13_checked : checkResidualEntry residual13 = true := by decide +kernel

/-- V9E14_005, conservative residual 2. -/
def residual14 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 1, 2, 0, 3, 25]
  trails := [[⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨3, 1, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩, ⟨6, 2, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩], [⟨3, 1, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩, ⟨6, 2, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨3, 1, 2⟩, ⟨1, 2, 4⟩, ⟨4, 4, 5⟩, ⟨6, 5, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩], [⟨3, 1, 2⟩, ⟨1, 2, 4⟩, ⟨4, 4, 5⟩, ⟨6, 5, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩], [⟨3, 1, 2⟩, ⟨1, 2, 4⟩, ⟨4, 4, 5⟩, ⟨6, 5, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩], [⟨3, 1, 2⟩, ⟨1, 2, 4⟩, ⟨4, 4, 5⟩, ⟨6, 5, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] }

def residual14_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual14_noncrossing :
    checkNoncrossingWitnesses residual14.incidence residual14_rotations
      ⟨residual14.trails ++ residual14.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual14_checked : checkResidualEntry residual14 = true := by decide +kernel

/-- V9E14_005, conservative residual 3. -/
def residual15 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 2, 3, 3, 2, 10]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1] }

def residual15_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual15_noncrossing :
    checkNoncrossingWitnesses residual15.incidence residual15_rotations
      ⟨residual15.trails ++ residual15.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual15_checked : checkResidualEntry residual15 = true := by decide +kernel

/-- V9E14_005, conservative residual 4. -/
def residual16 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 2, 3, 3, 2, 16]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1] }

def residual16_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual16_noncrossing :
    checkNoncrossingWitnesses residual16.incidence residual16_rotations
      ⟨residual16.trails ++ residual16.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual16_checked : checkResidualEntry residual16 = true := by decide +kernel

/-- V9E14_005, conservative residual 5. -/
def residual17 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6, 7]], [(0, 3), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 2, 3, 3, 2, 30]
  trails := [[⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩], [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1, 1, 1, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] }

def residual17_rotations : VertexRotations := [[0, 2, 6], [2, 3, 4, 5], [1, 3, 6], [2, 3, 6], [1, 3, 4], [1, 4, 6], [4, 5, 6], [0, 5, 6], [0, 2, 5]]

theorem residual17_noncrossing :
    checkNoncrossingWitnesses residual17.incidence residual17_rotations
      ⟨residual17.trails ++ residual17.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual17_checked : checkResidualEntry residual17 = true := by decide +kernel

/-- V9E14_006, conservative residual 0. -/
def residual18 : ResidualEntry := {
  incidence := ⟨9, [[1, 7, 8], [2, 3, 4], [0, 6, 7, 8], [1, 2, 4, 5], [1, 5, 6, 7], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6]], [(0, 3), (0, 6), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 3, 3, 2, 0, 0]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨4, 5, 7⟩, [⟨5, 0, 2⟩, ⟨1, 2, 3⟩, ⟨6, 3, 4⟩, ⟨3, 4, 5⟩, ⟨4, 5, 7⟩, ⟨0, 7, 8⟩, ⟨2, 8, 6⟩]⟩]
  outcomes := [3] }

def residual18_rotations : VertexRotations := [[2, 5, 6], [0, 4, 3, 5], [1, 3, 5], [1, 5, 6], [1, 3, 6], [3, 4, 6], [2, 4, 6], [0, 2, 4], [0, 2, 5]]

theorem residual18_noncrossing :
    checkNoncrossingWitnesses residual18.incidence residual18_rotations
      ⟨residual18.trails ++ residual18.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual18_checked : checkResidualEntry residual18 = true := by decide +kernel

/-- V9E14_006, conservative residual 1. -/
def residual19 : ResidualEntry := {
  incidence := ⟨9, [[1, 7, 8], [2, 3, 4], [0, 6, 7, 8], [1, 2, 4, 5], [1, 5, 6, 7], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6]], [(0, 3), (0, 6), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 3, 3, 2, 0, 6]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨4, 5, 7⟩, [⟨5, 0, 2⟩, ⟨1, 2, 3⟩, ⟨6, 3, 4⟩, ⟨3, 4, 5⟩, ⟨4, 5, 7⟩, ⟨0, 7, 8⟩, ⟨2, 8, 6⟩]⟩]
  outcomes := [3] }

def residual19_rotations : VertexRotations := [[2, 5, 6], [0, 4, 3, 5], [1, 3, 5], [1, 5, 6], [1, 3, 6], [3, 4, 6], [2, 4, 6], [0, 2, 4], [0, 2, 5]]

theorem residual19_noncrossing :
    checkNoncrossingWitnesses residual19.incidence residual19_rotations
      ⟨residual19.trails ++ residual19.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual19_checked : checkResidualEntry residual19 = true := by decide +kernel

/-- V9E14_006, conservative residual 2. -/
def residual20 : ResidualEntry := {
  incidence := ⟨9, [[1, 7, 8], [2, 3, 4], [0, 6, 7, 8], [1, 2, 4, 5], [1, 5, 6, 7], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6]], [(0, 3), (0, 6), (0, 8), (1, 2), (1, 5), (1, 7), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 3, 3, 2, 0, 10]
  trails := [[⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩], [⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩], [⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩], [⟨5, 0, 3⟩, ⟨1, 3, 2⟩, ⟨3, 2, 4⟩, ⟨6, 4, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩], [⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩], [⟨5, 0, 3⟩, ⟨1, 3, 2⟩, ⟨3, 2, 4⟩, ⟨6, 4, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩]]
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨4, 5, 7⟩, [⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 5⟩, ⟨4, 5, 7⟩, ⟨0, 7, 8⟩, ⟨2, 8, 6⟩]⟩]
  outcomes := [3, 3, 3, 3, 4, 5, 6, 7, 8, 9] }

def residual20_rotations : VertexRotations := [[2, 5, 6], [0, 4, 3, 5], [1, 3, 5], [1, 5, 6], [1, 3, 6], [3, 4, 6], [2, 4, 6], [0, 2, 4], [0, 2, 5]]

theorem residual20_noncrossing :
    checkNoncrossingWitnesses residual20.incidence residual20_rotations
      ⟨residual20.trails ++ residual20.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual20_checked : checkResidualEntry residual20 = true := by decide +kernel

/-- V9E14_008, conservative residual 0. -/
def residual21 : ResidualEntry := {
  incidence := ⟨9, [[1, 2, 3], [0, 4, 5, 6], [0, 6, 7, 8], [1, 2, 4, 5], [1, 3, 8, 7], [1, 5, 6, 7], [0, 4, 2, 3, 8]], [(0, 4), (0, 6), (0, 8), (1, 2), (1, 3), (1, 5), (1, 7), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 2, 0, 0, 0, 3, 14]
  trails := [[⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 3⟩, ⟨0, 3, 2⟩], [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 3⟩, ⟨0, 3, 2⟩], [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 3⟩, ⟨0, 3, 2⟩], [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 3⟩, ⟨0, 3, 2⟩], [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 3⟩, ⟨4, 3, 1⟩, ⟨3, 1, 2⟩, ⟨0, 2, 3⟩], [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 3⟩, ⟨4, 3, 1⟩, ⟨3, 1, 2⟩, ⟨0, 2, 3⟩]]
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [0, 0, 0, 0, 4, 5, 6, 7, 8, 9] }

def residual21_rotations : VertexRotations := [[1, 2, 6], [0, 3, 5, 4], [0, 3, 6], [0, 4, 6], [1, 3, 6], [1, 3, 5], [1, 2, 5], [2, 4, 5], [2, 4, 6]]

theorem residual21_noncrossing :
    checkNoncrossingWitnesses residual21.incidence residual21_rotations
      ⟨residual21.trails ++ residual21.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual21_checked : checkResidualEntry residual21 = true := by decide +kernel

/-- V9E15_009, conservative residual 0. -/
def residual22 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [1, 2, 4], [1, 4, 5], [2, 3, 4], [0, 3, 2, 1, 8], [0, 3, 4, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 0, 6, 6, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨5, 0, 2⟩, [⟨0, 0, 6⟩, ⟨7, 6, 7⟩, ⟨1, 7, 0⟩, ⟨5, 0, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 4⟩, ⟨6, 4, 3⟩, ⟨4, 3, 4⟩]⟩, ⟨⟨5, 2, 8⟩, [⟨0, 0, 6⟩, ⟨7, 6, 7⟩, ⟨1, 7, 8⟩, ⟨5, 8, 2⟩, ⟨2, 2, 1⟩, ⟨3, 1, 4⟩, ⟨6, 4, 3⟩, ⟨4, 3, 4⟩]⟩, ⟨⟨6, 0, 4⟩, [⟨0, 0, 6⟩, ⟨7, 6, 7⟩, ⟨1, 7, 0⟩, ⟨6, 0, 4⟩, ⟨4, 4, 2⟩, ⟨5, 2, 1⟩, ⟨3, 1, 4⟩, ⟨2, 4, 1⟩]⟩, ⟨⟨6, 4, 6⟩, [⟨0, 0, 7⟩, ⟨1, 7, 8⟩, ⟨7, 8, 6⟩, ⟨6, 6, 4⟩, ⟨4, 4, 2⟩, ⟨5, 2, 1⟩, ⟨3, 1, 4⟩, ⟨2, 4, 1⟩]⟩, ⟨⟨7, 1, 7⟩, [⟨2, 1, 2⟩, ⟨4, 2, 4⟩, ⟨3, 4, 5⟩, ⟨6, 5, 3⟩, ⟨5, 3, 1⟩, ⟨7, 1, 7⟩, ⟨1, 7, 0⟩, ⟨0, 0, 7⟩]⟩, ⟨⟨7, 5, 7⟩, [⟨2, 1, 2⟩, ⟨4, 2, 3⟩, ⟨5, 3, 1⟩, ⟨3, 1, 4⟩, ⟨6, 4, 5⟩, ⟨7, 5, 7⟩, ⟨1, 7, 0⟩, ⟨0, 0, 7⟩]⟩]
  outcomes := [3] }

def residual22_rotations : VertexRotations := [[0, 1, 5, 6], [2, 3, 7, 5], [2, 4, 5], [4, 5, 6], [2, 3, 6, 4], [3, 6, 7], [0, 6, 7], [0, 1, 7], [1, 5, 7]]

theorem residual22_noncrossing :
    checkNoncrossingWitnesses residual22.incidence residual22_rotations
      ⟨residual22.trails ++ residual22.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual22_checked : checkResidualEntry residual22 = true := by decide +kernel

/-- V9E15_010, conservative residual 0. -/
def residual23 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 3], [1, 2, 4], [1, 4, 5], [1, 5, 6], [0, 4, 2, 3, 8], [0, 4, 5, 6, 7], [1, 3, 8, 7, 6]], [(0, 4), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 0, 6, 6, 2]
  trails := []
  notch := ⟨[5, 6, 7], [0, 7, 8], [3, 4, 6]⟩
  alternatives := []
  outcomes := [2] }

def residual23_rotations : VertexRotations := [[0, 5, 6], [1, 2, 3, 4, 7], [1, 2, 5], [1, 5, 7], [2, 3, 6, 5], [3, 4, 6], [4, 6, 7], [0, 6, 7], [0, 5, 7]]

theorem residual23_noncrossing :
    checkNoncrossingWitnesses residual23.incidence residual23_rotations
      ⟨residual23.trails ++ residual23.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual23_checked : checkResidualEntry residual23 = true := by decide +kernel

/-- V9E15_011, conservative residual 0. -/
def residual24 : ResidualEntry := {
  incidence := ⟨9, [[0, 5, 6], [0, 6, 7], [0, 7, 8], [1, 6, 7], [2, 3, 4], [0, 5, 4, 3, 8], [1, 2, 3, 8, 7], [1, 2, 4, 5, 6]], [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (2, 3), (2, 4), (3, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 0, 2, 5, 5]
  trails := []
  notch := ⟨[5, 6, 7], [2, 3, 4], [1, 5, 8]⟩
  alternatives := []
  outcomes := [2] }

def residual24_rotations : VertexRotations := [[0, 1, 2, 5], [3, 6, 7], [4, 6, 7], [4, 5, 6], [4, 5, 7], [0, 5, 7], [0, 1, 3, 7], [1, 2, 6, 3], [2, 5, 6]]

theorem residual24_noncrossing :
    checkNoncrossingWitnesses residual24.incidence residual24_rotations
      ⟨residual24.trails ++ residual24.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual24_checked : checkResidualEntry residual24 = true := by decide +kernel

/-- V9E15_033, conservative residual 0. -/
def residual25 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [1, 4, 5], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [0, 3, 2, 5, 6], [1, 5, 6, 7, 8]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 5), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 0, 1, 2, 2, 9]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨5, 3, 4⟩, [⟨0, 0, 6⟩, ⟨6, 6, 0⟩, ⟨1, 0, 7⟩, ⟨7, 7, 8⟩, ⟨4, 8, 3⟩, ⟨5, 3, 4⟩, ⟨2, 4, 5⟩, ⟨3, 5, 2⟩]⟩, ⟨⟨7, 1, 7⟩, [⟨0, 0, 6⟩, ⟨6, 6, 0⟩, ⟨4, 0, 8⟩, ⟨1, 8, 7⟩, ⟨7, 7, 1⟩, ⟨5, 1, 2⟩, ⟨3, 2, 4⟩, ⟨2, 4, 1⟩]⟩, ⟨⟨7, 5, 7⟩, [⟨0, 0, 6⟩, ⟨6, 6, 0⟩, ⟨4, 0, 8⟩, ⟨1, 8, 7⟩, ⟨7, 7, 5⟩, ⟨2, 5, 1⟩, ⟨5, 1, 2⟩, ⟨3, 2, 4⟩]⟩]
  outcomes := [3] }

def residual25_rotations : VertexRotations := [[0, 1, 4, 6], [2, 5, 4, 7], [3, 5, 6], [4, 5, 6], [2, 3, 5], [2, 3, 6, 7], [0, 6, 7], [0, 1, 7], [1, 4, 7]]

theorem residual25_noncrossing :
    checkNoncrossingWitnesses residual25.incidence residual25_rotations
      ⟨residual25.trails ++ residual25.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual25_checked : checkResidualEntry residual25 = true := by decide +kernel

/-- V9E15_057, conservative residual 0. -/
def residual26 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 4], [2, 3, 4], [0, 3, 4, 5], [0, 5, 6, 7], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 1, 8]], [(0, 3), (0, 5), (0, 7), (0, 8), (1, 2), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 3, 2, 0, 3, 6]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨4, 5, 7⟩, [⟨0, 0, 8⟩, ⟨6, 8, 7⟩, ⟨4, 7, 5⟩, ⟨3, 5, 3⟩, ⟨2, 3, 2⟩, ⟨7, 2, 1⟩, ⟨5, 1, 4⟩, ⟨1, 4, 2⟩]⟩, ⟨⟨7, 0, 2⟩, [⟨0, 0, 7⟩, ⟨6, 7, 6⟩, ⟨4, 6, 0⟩, ⟨7, 0, 2⟩, ⟨1, 2, 1⟩, ⟨5, 1, 4⟩, ⟨3, 4, 3⟩, ⟨2, 3, 4⟩]⟩, ⟨⟨7, 2, 8⟩, [⟨0, 0, 7⟩, ⟨4, 7, 6⟩, ⟨6, 6, 8⟩, ⟨7, 8, 2⟩, ⟨1, 2, 1⟩, ⟨5, 1, 4⟩, ⟨3, 4, 3⟩, ⟨2, 3, 4⟩]⟩]
  outcomes := [3] }

def residual26_rotations : VertexRotations := [[0, 4, 3, 7], [1, 5, 6, 7], [1, 2, 7], [2, 3, 7], [1, 2, 3, 5], [3, 4, 5], [4, 5, 6], [0, 4, 6], [0, 6, 7]]

theorem residual26_noncrossing :
    checkNoncrossingWitnesses residual26.incidence residual26_rotations
      ⟨residual26.trails ++ residual26.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual26_checked : checkResidualEntry residual26 = true := by decide +kernel

/-- V9E15_059, conservative residual 0. -/
def residual27 : ResidualEntry := {
  incidence := ⟨9, [[0, 6, 7], [0, 7, 8], [2, 4, 5], [0, 3, 1, 8], [1, 3, 2, 4], [1, 4, 5, 6], [1, 6, 7, 8], [0, 3, 2, 5, 6]], [(0, 3), (0, 6), (0, 7), (0, 8), (1, 3), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 1, 2, 0, 3, 2]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := []
  outcomes := [1] }

def residual27_rotations : VertexRotations := [[0, 1, 3, 7], [3, 4, 5, 6], [2, 4, 7], [3, 4, 7], [2, 4, 5], [2, 5, 7], [0, 6, 5, 7], [0, 1, 6], [1, 3, 6]]

theorem residual27_noncrossing :
    checkNoncrossingWitnesses residual27.incidence residual27_rotations
      ⟨residual27.trails ++ residual27.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual27_checked : checkResidualEntry residual27 = true := by decide +kernel

/-- V9E15_068, conservative residual 0. -/
def residual28 : ResidualEntry := {
  incidence := ⟨9, [[0, 7, 8], [1, 2, 4], [2, 3, 4], [0, 5, 6, 7], [1, 2, 3, 8], [1, 4, 5, 6], [1, 6, 7, 8], [0, 5, 4, 3, 8]], [(0, 5), (0, 7), (0, 8), (1, 2), (1, 4), (1, 6), (1, 8), (2, 3), (2, 4), (3, 4), (3, 8), (4, 5), (5, 6), (6, 7), (7, 8)]⟩
  original := [0, 0, 0, 2, 0, 0, 3, 6]
  trails := []
  notch := ⟨[], [], []⟩
  alternatives := [⟨⟨3, 5, 7⟩, [⟨0, 0, 8⟩, ⟨6, 8, 7⟩, ⟨3, 7, 5⟩, ⟨5, 5, 1⟩, ⟨4, 1, 3⟩, ⟨7, 3, 4⟩, ⟨2, 4, 2⟩, ⟨1, 2, 1⟩]⟩, ⟨⟨4, 2, 8⟩, [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨6, 6, 8⟩, ⟨4, 8, 2⟩, ⟨1, 2, 1⟩, ⟨5, 1, 4⟩, ⟨7, 4, 3⟩, ⟨2, 3, 4⟩]⟩]
  outcomes := [3] }

def residual28_rotations : VertexRotations := [[0, 3, 7], [1, 4, 6, 5], [1, 2, 4], [2, 4, 7], [1, 2, 7, 5], [3, 5, 7], [3, 5, 6], [0, 3, 6], [0, 6, 4, 7]]

theorem residual28_noncrossing :
    checkNoncrossingWitnesses residual28.incidence residual28_rotations
      ⟨residual28.trails ++ residual28.alternatives.map Alternative.trail⟩ = true := by decide +kernel

theorem residual28_checked : checkResidualEntry residual28 = true := by decide +kernel

def entries : List ResidualEntry := [residual00, residual01, residual02, residual03, residual04, residual05, residual06, residual07, residual08, residual09, residual10, residual11, residual12, residual13, residual14, residual15, residual16, residual17, residual18, residual19, residual20, residual21, residual22, residual23, residual24, residual25, residual26, residual27, residual28]

theorem entries_checked (e : ResidualEntry) (he : e ∈ entries) :
    checkResidualEntry e = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact residual00_checked
  · exact residual01_checked
  · exact residual02_checked
  · exact residual03_checked
  · exact residual04_checked
  · exact residual05_checked
  · exact residual06_checked
  · exact residual07_checked
  · exact residual08_checked
  · exact residual09_checked
  · exact residual10_checked
  · exact residual11_checked
  · exact residual12_checked
  · exact residual13_checked
  · exact residual14_checked
  · exact residual15_checked
  · exact residual16_checked
  · exact residual17_checked
  · exact residual18_checked
  · exact residual19_checked
  · exact residual20_checked
  · exact residual21_checked
  · exact residual22_checked
  · exact residual23_checked
  · exact residual24_checked
  · exact residual25_checked
  · exact residual26_checked
  · exact residual27_checked
  · exact residual28_checked

theorem entries_noncrossing (e : ResidualEntry) (he : e ∈ entries) :
    ∃ rotations, checkNoncrossingWitnesses e.incidence rotations
      ⟨e.trails ++ e.alternatives.map Alternative.trail⟩ = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨residual00_rotations, residual00_noncrossing⟩
  · exact ⟨residual01_rotations, residual01_noncrossing⟩
  · exact ⟨residual02_rotations, residual02_noncrossing⟩
  · exact ⟨residual03_rotations, residual03_noncrossing⟩
  · exact ⟨residual04_rotations, residual04_noncrossing⟩
  · exact ⟨residual05_rotations, residual05_noncrossing⟩
  · exact ⟨residual06_rotations, residual06_noncrossing⟩
  · exact ⟨residual07_rotations, residual07_noncrossing⟩
  · exact ⟨residual08_rotations, residual08_noncrossing⟩
  · exact ⟨residual09_rotations, residual09_noncrossing⟩
  · exact ⟨residual10_rotations, residual10_noncrossing⟩
  · exact ⟨residual11_rotations, residual11_noncrossing⟩
  · exact ⟨residual12_rotations, residual12_noncrossing⟩
  · exact ⟨residual13_rotations, residual13_noncrossing⟩
  · exact ⟨residual14_rotations, residual14_noncrossing⟩
  · exact ⟨residual15_rotations, residual15_noncrossing⟩
  · exact ⟨residual16_rotations, residual16_noncrossing⟩
  · exact ⟨residual17_rotations, residual17_noncrossing⟩
  · exact ⟨residual18_rotations, residual18_noncrossing⟩
  · exact ⟨residual19_rotations, residual19_noncrossing⟩
  · exact ⟨residual20_rotations, residual20_noncrossing⟩
  · exact ⟨residual21_rotations, residual21_noncrossing⟩
  · exact ⟨residual22_rotations, residual22_noncrossing⟩
  · exact ⟨residual23_rotations, residual23_noncrossing⟩
  · exact ⟨residual24_rotations, residual24_noncrossing⟩
  · exact ⟨residual25_rotations, residual25_noncrossing⟩
  · exact ⟨residual26_rotations, residual26_noncrossing⟩
  · exact ⟨residual27_rotations, residual27_noncrossing⟩
  · exact ⟨residual28_rotations, residual28_noncrossing⟩

theorem entries_size : entries.length = 29 := by decide +kernel

theorem refined_assignment_count :
    (entries.map fun e => (assignmentsFor (refinementTable e.incidence e.original)).length).sum
      = 140 := by decide +kernel

theorem entries_covered (e : ResidualEntry) (he : e ∈ entries)
    (a : Assignment) (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ResidualCovered e a :=
  checkResidualEntry_sound e (entries_checked e he) a ha

theorem entries_noncrossing_covered (e : ResidualEntry) (he : e ∈ entries)
    (a : Assignment) (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ∃ rotations, NoncrossingResidualCovered e rotations a := by
  obtain ⟨rotations, hnc⟩ := entries_noncrossing e he
  exact ⟨rotations, checkResidualEntry_noncrossing_sound e rotations
    (entries_checked e he) hnc a ha⟩

end Ununfoldability.Vertex.Minima.ResidualData

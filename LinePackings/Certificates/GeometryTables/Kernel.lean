module

public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Certificates.Geometry.RotationFaceOrbitsMask
public import LinePackings.Certificates.Geometry.RotationJoinTreeFast
public import LinePackings.Certificates.Geometry.PackedSectorsKernel
public import LinePackings.Certificates.GeometryTables.DartMaskKernel
public import LinePackings.Certificates.Angles.Checks

/-! # The finite checks selected by each map rule

Decode a row once. A bitmap comparison checks its two signed darts per
edge and the partition of its lifted darts into face cycles. The remaining
checks read just the data the geometric interpretation of this rule needs.
-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables
open Census Census.PackedDisk LinePackings.Certificates.Map

inductive Need
  | rotation
  | sectors
  | oriented
  | angles
  deriving DecidableEq

def Need.code : Need → ℕ
  | .rotation => 1
  | .sectors => 2
  | .oriented => 3
  | .angles => 4

noncomputable def fastExtra {N : ℕ} (t : ℕ) (e : CatalogueRotation N) (fs : List (List ℕ)) :
    Need → Bool
  | .rotation => true
  | .sectors => sectorCyclesCheck t
  | .oriented => sectorCyclesCheck t && e.checkFaceConnectivity e.directedJoinTree
  | .angles => sectorCyclesCheck t && AngleChecks.starts N t fs

noncomputable def fastEntry {N : ℕ} (t : ℕ) (e : CatalogueRotation N) (need : Need) : Bool :=
  let fs := e.dartFaces
  DartMask.check N t e && checkFaceOrbitsFast t fs && fastExtra t e fs need

noncomputable def rowCheck (N t : ℕ) (need : Need) : Bool :=
  (decodeRotation? N t).any fun e => fastEntry t e need

/-- Three bits per source index. Zero denotes a row settled by another
argument, such as a signed subgraph obstruction. -/
noncomputable def checkCode {N : ℕ} (_ : 0 < N) (t : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => rowCheck N t .rotation
  | 2 => rowCheck N t .sectors
  | 3 => rowCheck N t .oriented
  | 4 => rowCheck N t .angles
  | _ => false

def codeAt (blocks : Array ℕ) (i : ℕ) : ℕ := (blocks[i / 128]?.getD 0 >>> (3 * (i % 128))) % 8

def Between (test : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → test i = true

theorem between_of_check {test : ℕ → Bool} {lo hi : ℕ}
    (h : (List.range (hi-lo)).all (fun j => test (lo+j)) = true) : Between test lo hi := by
  intro i hlo hhi
  have hmem : i-lo ∈ List.range (hi-lo) := List.mem_range.mpr (by omega)
  simpa only [show lo+(i-lo) = i by omega] using List.all_eq_true.mp h _ hmem

theorem Between.join {test : ℕ → Bool} {lo mid hi : ℕ}
    (h₁ : Between test lo mid) (h₂ : Between test mid hi) : Between test lo hi := by
  intro i hlo hhi
  by_cases hm : i < mid
  · exact h₁ i hlo hm
  · exact h₂ i (Nat.le_of_not_gt hm) hhi

end LinePackings.Certificates.GeometryTables

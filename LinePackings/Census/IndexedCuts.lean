module

public import LinePackings.Census.PackedCatalogueHints
public import LinePackings.Geometry.FiniteSearchComposition

/-! # Indexed cut membership with checked equality of the full proposed state -/

@[expose] public section
namespace LinePackings.Census

structure CoveredRoots (b : Bounds) (cycle : ℕ) (P : RawState → Prop) where
  roots : List RawState
  covers : ∀ {s}, s ∈ roots → ∀ {t},
    Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t → terminal t = true → P t

structure CutIndex where
  size : ℕ
  offsets : Array ℕ
  slots : Array ℕ

def CutIndex.digit (a : Array ℕ) (width i : ℕ) : ℕ :=
  ((a[i/32]?.getD 0) >>> (width*(i%32))) % (1 <<< width)

def CutIndex.position (index : CutIndex) (s : RawState) : ℕ :=
  let h := faceHistoryCode s.faces
  let bucket := h % 1000003 % index.size
  let atSlot := (h % 1000033 + digit index.offsets 16 bucket) % index.size
  digit index.slots 32 atSlot

def CutIndex.hit {b : Bounds} {cycle : ℕ} {P : RawState → Prop}
    (index : CutIndex) (groups : Array (CoveredRoots b cycle P)) (s : RawState) : Bool :=
  let code := index.position s
  if code = 0 then false else
    (groups[(code-1)/65536]?).any fun g => (g.roots[(code-1)%65536]?).any (fun t => t == s)

theorem CutIndex.covers {b : Bounds} {cycle : ℕ} {P : RawState → Prop} (index : CutIndex)
    (groups : Array (CoveredRoots b cycle P)) {s t : RawState} (h : index.hit groups s = true)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t)
    (ht : terminal t = true) : P t := by
  unfold hit at h
  dsimp only at h
  split at h
  · contradiction
  · cases hg : groups[(index.position s-1)/65536]? with
    | none => simp only [hg,Option.any_none,Bool.false_eq_true] at h
    | some g =>
      cases hr : g.roots[(index.position s-1)%65536]? with
      | none => simp only [hg,Option.any_some,hr,Option.any_none,Bool.false_eq_true] at h
      | some a =>
        have he : a = s := by simpa only [hg,Option.any_some,hr,beq_iff_eq] using h
        exact g.covers (he ▸ List.mem_of_getElem? hr) hp ht

end LinePackings.Census

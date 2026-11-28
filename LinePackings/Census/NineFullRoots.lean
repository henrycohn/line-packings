module

public import LinePackings.Census.NineCatalogueData
public import LinePackings.Census.PackedCatalogueHints
public import LinePackings.Census.PackedRotationPatterns
public import LinePackings.Census.IndexedCuts
public import LinePackings.Census.EdgeLookup

/-! # Full nine-line marked coverage without a search through a list of allowed indices -/

@[expose] public section
namespace LinePackings.Census.NineFullRoots

def Accepted (s : RawState) : Prop :=
  (∃ v < s.nextVertex-4, cornerWeight 4 s v ≤ 10) ∨
  ∃ (w : RotationWitness 9) (i : Fin NineCatalogue.size), w.Matches (NineCatalogue.entry i) 4 s

def valid (w : RotationWitness 9) (code : RotationCode) (s : RawState) : Prop :=
  s.nextVertex-4 = code.order ∧
  (∀ i : Fin 9, (w.permutation i).val < s.nextVertex-4 ↔ i.val < code.order) ∧
  EdgeLookup.Matches s (PackedGram.pattern code.edges) w ∧
  ((rawLiftedFaces 4 s).map startAtLeast).Perm ((w.mappedFaces (code.entry 9)).map startAtLeast)

instance decidableValid (w : RotationWitness 9) (code : RotationCode) (s : RawState) :
    Decidable (valid w code s) := by unfold valid; infer_instance

def accept (hints : PackedHints) (s : RawState) : Bool :=
  (readRotationWitness 9 (hints.code 9 s.faces)).any fun w =>
    decide (w.which < NineCatalogue.size) &&
    (NineCatalogue.code? w.which).any fun code => decide (valid w code s)

theorem accepted {hints : PackedHints} {s : RawState} (h : accept hints s = true) : Accepted s := by
  cases hw : readRotationWitness 9 (hints.code 9 s.faces) with
  | none => simp only [accept,hw,Option.any_none,Bool.false_eq_true] at h
  | some w =>
    simp only [accept,hw,Option.any_some,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨hi,hv⟩ := h
    cases he : NineCatalogue.code? w.which with
    | none => simp only [he,Option.any_none,Bool.false_eq_true] at hv
    | some c =>
      have good : valid w c s := by simpa only [he,Option.any_some,decide_eq_true_eq] using hv
      refine Or.inr ⟨w,⟨w.which,hi⟩,?_⟩
      simp only [NineCatalogue.entry,he,Option.getD_some,RotationWitness.Matches]
      have ep : (c.entry 9).pattern = PackedGram.pattern c.edges := funext fun i => funext (c.entry_pattern i)
      exact ⟨good.1,good.2.1,ep ▸ (EdgeLookup.matches_iff _ _ _).mp good.2.2.1,good.2.2.2⟩

end LinePackings.Census.NineFullRoots

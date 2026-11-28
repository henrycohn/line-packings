module

public import LinePackings.Census.NineFullRoots
public import LinePackings.Census.StreamingCatalogue
public import LinePackings.Census.CompactRotationHints
public import LinePackings.Census.StateFromFaces

/-! # Nine-line catalogue coverage during the pruned disk traversal -/

@[expose] public section
namespace LinePackings.Census.NineBudgetRoots
open NineFullRoots (Accepted accept)

/-- The proposed state is compared in full at the parent cut. -/
def root (regions fresh faces : ℕ) : RawState :=
  rawStateOfEncodedFaces 4 regions fresh faces

def checked (hints : PackedHints) (s : RawState) : Bool :=
  catalogueCheck ⟨9, 5, 7⟩ 4 14 (accept hints) s

def checkedGroup (roots : List RawState) (hints : PackedHints) (h : roots.all (checked hints) = true) :
    CoveredRoots ⟨9, 5, 7⟩ 4 Accepted := by
  refine ⟨roots, ?_⟩
  intro s hs t hp ht
  rcases weight_or_accept_of_catalogueCheck (List.all_eq_true.mp h s hs) hp ht with hw | hm
  · exact Or.inl hw
  · exact NineFullRoots.accepted hm

end LinePackings.Census.NineBudgetRoots

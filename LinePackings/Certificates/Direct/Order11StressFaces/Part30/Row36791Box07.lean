module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part30.Row36791Data

/-! # Gram checks for row 36791 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36791_7_start : Option (Grid 11) :=
  some (angleStart row36791Pattern row36791Cuts (199376114722296, 201095574986278))

def box36791_7_gram0 : Tree 11 := .close 1 0x5410

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36791_7_gram0_checked : box36791_7_gram0.checkToFrom row36791Orientation.signs (fun _ => false) box36791_7_start = true := by
  decide +kernel

def box36791_7 : CoherenceTree 11 := .box box36791_7_gram0

theorem box36791_7_checked : box36791_7.withAngles row36791Pattern row36791Orientation.signs row36791Cuts
    (fun _ _ => false) (199376114722296, 201095574986278) = true := box36791_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

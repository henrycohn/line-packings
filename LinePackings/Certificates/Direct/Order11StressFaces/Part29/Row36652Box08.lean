module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data

/-! # Gram checks for row 36652 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36652_8_start : Option (Grid 11) :=
  some (angleStart row36652Pattern row36652Cuts (199376114722296, 201095574986278))

def box36652_8_gram0 : Tree 11 := .close 1 0x6310

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36652_8_gram0_checked : box36652_8_gram0.checkToFrom row36652Orientation.signs (fun _ => false) box36652_8_start = true := by
  decide +kernel

def box36652_8 : CoherenceTree 11 := .box box36652_8_gram0

theorem box36652_8_checked : box36652_8.withAngles row36652Pattern row36652Orientation.signs row36652Cuts
    (fun _ _ => false) (199376114722296, 201095574986278) = true := box36652_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

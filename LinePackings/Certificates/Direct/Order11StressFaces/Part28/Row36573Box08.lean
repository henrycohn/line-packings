module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part28.Row36573Data

/-! # Gram checks for row 36573 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36573_8_start : Option (Grid 11) :=
  some (angleStart row36573Pattern row36573Cuts (199376114722296, 201095574986278))

def box36573_8_gram0 : Tree 11 := .close 1 0xa310

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36573_8_gram0_checked : box36573_8_gram0.checkToFrom row36573Orientation.signs (fun _ => false) box36573_8_start = true := by
  decide +kernel

def box36573_8 : CoherenceTree 11 := .box box36573_8_gram0

theorem box36573_8_checked : box36573_8.withAngles row36573Pattern row36573Orientation.signs row36573Cuts
    (fun _ _ => false) (199376114722296, 201095574986278) = true := box36573_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

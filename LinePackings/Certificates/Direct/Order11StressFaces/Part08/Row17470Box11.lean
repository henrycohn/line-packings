module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

/-! # Gram checks for row 17470 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box17470_11_start : Option (Grid 11) :=
  some (angleStart row17470Pattern row17470Cuts (199376114722296, 201095574986278))

def box17470_11_gram0 : Tree 11 := .close 1 0x7210

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box17470_11_gram0_checked : box17470_11_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_11_start = true := by
  decide +kernel

def box17470_11 : CoherenceTree 11 := .box box17470_11_gram0

theorem box17470_11_checked : box17470_11.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (199376114722296, 201095574986278) = true := box17470_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

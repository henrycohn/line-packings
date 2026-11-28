module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

/-! # Gram checks for row 17470 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box17470_10_start : Option (Grid 11) :=
  some (angleStart row17470Pattern row17470Cuts (198516384590305, 199376114722296))

def box17470_10_gram0 : Tree 11 := .close 18 0x2196619591a4a194a1729172517297622170a9656130a675a27592656372607295627062

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box17470_10_gram0_checked : box17470_10_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_10_start = true := by
  decide +kernel

def box17470_10 : CoherenceTree 11 := .box box17470_10_gram0

theorem box17470_10_checked : box17470_10.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (198516384590305, 199376114722296) = true := box17470_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

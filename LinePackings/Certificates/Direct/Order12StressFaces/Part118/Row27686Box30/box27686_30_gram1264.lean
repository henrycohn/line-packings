module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1263_left.bind (run row27686Orientation.signs 30 0x817484909810917497838173807387a18091408190318490719481939173408190318490918098109174978384a1984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_30_gram1264_run0 : Option (Grid 12) := box27686_30_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1264_run0_eq : (box27686_30_gram1263_left.bind (run row27686Orientation.signs 30 0x817484909810917497838173807387a18091408190318490719481939173408190318490918098109174978384a1984084a7807387a1a47184717031)) = box27686_30_gram1264_run0 := by decide +kernel

private theorem box27686_30_gram1264_run : box27686_30_gram1263_left.bind (run row27686Orientation.signs 30 0x817484909810917497838173807387a18091408190318490719481939173408190318490918098109174978384a1984084a7807387a1a47184717031) = box27686_30_gram1264_run0 :=
  box27686_30_gram1264_run0_eq

def box27686_30_gram1264 : Tree 12 := .close 30 0x817484909810917497838173807387a18091408190318490719481939173408190318490918098109174978384a1984084a7807387a1a47184717031
theorem box27686_30_gram1264_checked : box27686_30_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1263_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1264_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

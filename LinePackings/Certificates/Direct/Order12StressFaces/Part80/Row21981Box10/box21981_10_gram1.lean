module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.Bounds

/-! # Gram checks for row 21981 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21981_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram0_left.bind (run row21981Orientation.signs 32 0x87517130731085baba8571857064607285717351713085ba4076ba857185706460728571735171304076718570646072857173517130732032107185706421536072703285717490713073203210))).map Grid.toRows)
private def box21981_10_gram1_run0 : Option (Grid 12) := box21981_10_gram1_run0Rows.map Grid.ofRows
private theorem box21981_10_gram1_run0_eq : (box21981_10_gram0_left.bind (run row21981Orientation.signs 32 0x87517130731085baba8571857064607285717351713085ba4076ba857185706460728571735171304076718570646072857173517130732032107185706421536072703285717490713073203210)) = box21981_10_gram1_run0 := by decide +kernel

private def box21981_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram1_run0.bind (run row21981Orientation.signs 7 0x87517130731085baba8571857064))).map Grid.toRows)
private def box21981_10_gram1_run32 : Option (Grid 12) := box21981_10_gram1_run32Rows.map Grid.ofRows
private theorem box21981_10_gram1_run32_eq : (box21981_10_gram1_run0.bind (run row21981Orientation.signs 7 0x87517130731085baba8571857064)) = box21981_10_gram1_run32 := by decide +kernel

private theorem box21981_10_gram1_run : box21981_10_gram0_left.bind (run row21981Orientation.signs 39 0x87517130731085baba8571857064607285717351713085ba4076ba857185706460728571735171304076718570646072857173517130732032107185706421536072703285717490713073203210) = box21981_10_gram1_run32 :=
  run_from_eq row21981Orientation.signs 32 7 0x87517130731085baba8571857064607285717351713085ba4076ba857185706460728571735171304076718570646072857173517130732032107185706421536072703285717490713073203210 box21981_10_gram1_run0_eq (box21981_10_gram1_run32_eq)

def box21981_10_gram1 : Tree 12 := .close 39 0x87517130731085baba8571857064607285717351713085ba4076ba857185706460728571735171304076718570646072857173517130732032107185706421536072703285717490713073203210
theorem box21981_10_gram1_checked : box21981_10_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_10_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

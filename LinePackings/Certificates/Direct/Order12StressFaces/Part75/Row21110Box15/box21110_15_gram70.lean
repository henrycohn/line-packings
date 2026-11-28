module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box15.Bounds

/-! # Gram checks for row 21110 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram69_left.bind (run row21110Orientation.signs 13 0x8453803285718271904281328271927381325371827173207120))).map Grid.toRows)
private def box21110_15_gram70_run0 : Option (Grid 12) := box21110_15_gram70_run0Rows.map Grid.ofRows
private theorem box21110_15_gram70_run0_eq : (box21110_15_gram69_left.bind (run row21110Orientation.signs 13 0x8453803285718271904281328271927381325371827173207120)) = box21110_15_gram70_run0 := by decide +kernel

private theorem box21110_15_gram70_run : box21110_15_gram69_left.bind (run row21110Orientation.signs 13 0x8453803285718271904281328271927381325371827173207120) = box21110_15_gram70_run0 :=
  box21110_15_gram70_run0_eq

private def box21110_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram70_run0 0 0 1 2 (98152901343007) false).map Grid.toRows)
private def box21110_15_gram70_left : Option (Grid 12) := box21110_15_gram70_leftRows.map Grid.ofRows
private theorem box21110_15_gram70_left_eq : splitChild? row21110Orientation.signs box21110_15_gram70_run0 0 0 1 2 (98152901343007) false = box21110_15_gram70_left := by decide +kernel

private def box21110_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_15_gram70_run0 0 0 1 2 (98152901343007) true).map Grid.toRows)
private def box21110_15_gram70_right : Option (Grid 12) := box21110_15_gram70_rightRows.map Grid.ofRows
private theorem box21110_15_gram70_right_eq : splitChild? row21110Orientation.signs box21110_15_gram70_run0 0 0 1 2 (98152901343007) true = box21110_15_gram70_right := by decide +kernel

private def box21110_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram70_left.bind (run row21110Orientation.signs 32 0x947074857094907475328571537174905470712074857385709490739342753281328571537182717321749085407420541074859273907384537532813271328032857150217320712042103210))).map Grid.toRows)
private def box21110_15_gram71_run0 : Option (Grid 12) := box21110_15_gram71_run0Rows.map Grid.ofRows
private theorem box21110_15_gram71_run0_eq : (box21110_15_gram70_left.bind (run row21110Orientation.signs 32 0x947074857094907475328571537174905470712074857385709490739342753281328571537182717321749085407420541074859273907384537532813271328032857150217320712042103210)) = box21110_15_gram71_run0 := by decide +kernel

private def box21110_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram71_run0.bind (run row21110Orientation.signs 7 0x9470748570949074753285715371))).map Grid.toRows)
private def box21110_15_gram71_run32 : Option (Grid 12) := box21110_15_gram71_run32Rows.map Grid.ofRows
private theorem box21110_15_gram71_run32_eq : (box21110_15_gram71_run0.bind (run row21110Orientation.signs 7 0x9470748570949074753285715371)) = box21110_15_gram71_run32 := by decide +kernel

private theorem box21110_15_gram71_run : box21110_15_gram70_left.bind (run row21110Orientation.signs 39 0x947074857094907475328571537174905470712074857385709490739342753281328571537182717321749085407420541074859273907384537532813271328032857150217320712042103210) = box21110_15_gram71_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0x947074857094907475328571537174905470712074857385709490739342753281328571537182717321749085407420541074859273907384537532813271328032857150217320712042103210 box21110_15_gram71_run0_eq (box21110_15_gram71_run32_eq)

def box21110_15_gram71 : Tree 12 := .close 39 0x947074857094907475328571537174905470712074857385709490739342753281328571537182717321749085407420541074859273907384537532813271328032857150217320712042103210
private theorem box21110_15_gram71_checked : box21110_15_gram71.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box21110_15_gram71_run (by decide +kernel)

private def box21110_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_15_gram70_right.bind (run row21110Orientation.signs 11 0x21877183817381727132732182402130712042103210))).map Grid.toRows)
private def box21110_15_gram72_run0 : Option (Grid 12) := box21110_15_gram72_run0Rows.map Grid.ofRows
private theorem box21110_15_gram72_run0_eq : (box21110_15_gram70_right.bind (run row21110Orientation.signs 11 0x21877183817381727132732182402130712042103210)) = box21110_15_gram72_run0 := by decide +kernel

private theorem box21110_15_gram72_run : box21110_15_gram70_right.bind (run row21110Orientation.signs 11 0x21877183817381727132732182402130712042103210) = box21110_15_gram72_run0 :=
  box21110_15_gram72_run0_eq

def box21110_15_gram72 : Tree 12 := .close 11 0x21877183817381727132732182402130712042103210
private theorem box21110_15_gram72_checked : box21110_15_gram72.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box21110_15_gram72_run (by decide +kernel)

def box21110_15_gram70 : Tree 12 := .split 13 0x8453803285718271904281328271927381325371827173207120 1 2 (98152901343007) box21110_15_gram71 box21110_15_gram72
theorem box21110_15_gram70_checked : box21110_15_gram70.checkToFrom row21110Orientation.signs (fun _ => false) box21110_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box21110_15_gram70_run box21110_15_gram70_left_eq box21110_15_gram70_right_eq box21110_15_gram71_checked box21110_15_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

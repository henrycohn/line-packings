module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27121_0_start : Option (Grid 12) := box27121_0_startRows.map Grid.ofRows
private theorem box27121_0_start_eq : (some (angleStart row27121Pattern row27121Cuts (203787883138514, 204157319045446))) = box27121_0_start := by decide +kernel

private def box27121_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_start.bind (run row27121Orientation.signs 9 0xa2b742b650a3a953a053a043938190418531))).map Grid.toRows)
private def box27121_0_gram0_run0 : Option (Grid 12) := box27121_0_gram0_run0Rows.map Grid.ofRows
private theorem box27121_0_gram0_run0_eq : (box27121_0_start.bind (run row27121Orientation.signs 9 0xa2b742b650a3a953a053a043938190418531)) = box27121_0_gram0_run0 := by decide +kernel

private theorem box27121_0_gram0_run : box27121_0_start.bind (run row27121Orientation.signs 9 0xa2b742b650a3a953a053a043938190418531) = box27121_0_gram0_run0 :=
  box27121_0_gram0_run0_eq

private def box27121_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
private def box27121_0_gram0_left : Option (Grid 12) := box27121_0_gram0_leftRows.map Grid.ofRows
private theorem box27121_0_gram0_left_eq : splitChild? row27121Orientation.signs box27121_0_gram0_run0 0 0 0 7 (108883598559678) false = box27121_0_gram0_left := by decide +kernel

private def box27121_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
private def box27121_0_gram0_right : Option (Grid 12) := box27121_0_gram0_rightRows.map Grid.ofRows
private theorem box27121_0_gram0_right_eq : splitChild? row27121Orientation.signs box27121_0_gram0_run0 0 0 0 7 (108883598559678) true = box27121_0_gram0_right := by decide +kernel

private def box27121_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram0_left.bind (run row27121Orientation.signs 15 0x40977095907590517450509770955091905190a75097a05390a750979072))).map Grid.toRows)
private def box27121_0_gram1_run0 : Option (Grid 12) := box27121_0_gram1_run0Rows.map Grid.ofRows
private theorem box27121_0_gram1_run0_eq : (box27121_0_gram0_left.bind (run row27121Orientation.signs 15 0x40977095907590517450509770955091905190a75097a05390a750979072)) = box27121_0_gram1_run0 := by decide +kernel

private theorem box27121_0_gram1_run : box27121_0_gram0_left.bind (run row27121Orientation.signs 15 0x40977095907590517450509770955091905190a75097a05390a750979072) = box27121_0_gram1_run0 :=
  box27121_0_gram1_run0_eq

def box27121_0_gram1 : Tree 12 := .close 15 0x40977095907590517450509770955091905190a75097a05390a750979072
private theorem box27121_0_gram1_checked : box27121_0_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27121_0_gram1_run (by decide +kernel)

private def box27121_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram0_right.bind (run row27121Orientation.signs 2 0xb0727320))).map Grid.toRows)
private def box27121_0_gram2_run0 : Option (Grid 12) := box27121_0_gram2_run0Rows.map Grid.ofRows
private theorem box27121_0_gram2_run0_eq : (box27121_0_gram0_right.bind (run row27121Orientation.signs 2 0xb0727320)) = box27121_0_gram2_run0 := by decide +kernel

private theorem box27121_0_gram2_run : box27121_0_gram0_right.bind (run row27121Orientation.signs 2 0xb0727320) = box27121_0_gram2_run0 :=
  box27121_0_gram2_run0_eq

private def box27121_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram2_run0 0 0 4 7 (-113794553694856) false).map Grid.toRows)
private def box27121_0_gram2_left : Option (Grid 12) := box27121_0_gram2_leftRows.map Grid.ofRows
private theorem box27121_0_gram2_left_eq : splitChild? row27121Orientation.signs box27121_0_gram2_run0 0 0 4 7 (-113794553694856) false = box27121_0_gram2_left := by decide +kernel

private def box27121_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram2_run0 0 0 4 7 (-113794553694856) true).map Grid.toRows)
private def box27121_0_gram2_right : Option (Grid 12) := box27121_0_gram2_rightRows.map Grid.ofRows
private theorem box27121_0_gram2_right_eq : splitChild? row27121Orientation.signs box27121_0_gram2_run0 0 0 4 7 (-113794553694856) true = box27121_0_gram2_right := by decide +kernel

private theorem box27121_0_gram3_run : box27121_0_gram2_left.bind (run row27121Orientation.signs 0 0x0) = box27121_0_gram2_left :=
  run_from_zero row27121Orientation.signs 0 box27121_0_gram2_left

private def box27121_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram2_left 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27121_0_gram3_left : Option (Grid 12) := box27121_0_gram3_leftRows.map Grid.ofRows
private theorem box27121_0_gram3_left_eq : splitChild? row27121Orientation.signs box27121_0_gram2_left 0 0 0 7 (156520458802562) false = box27121_0_gram3_left := by decide +kernel

private def box27121_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram2_left 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27121_0_gram3_right : Option (Grid 12) := box27121_0_gram3_rightRows.map Grid.ofRows
private theorem box27121_0_gram3_right_eq : splitChild? row27121Orientation.signs box27121_0_gram2_left 0 0 0 7 (156520458802562) true = box27121_0_gram3_right := by decide +kernel

private def box27121_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram3_left.bind (run row27121Orientation.signs 2 0x80737340))).map Grid.toRows)
private def box27121_0_gram4_run0 : Option (Grid 12) := box27121_0_gram4_run0Rows.map Grid.ofRows
private theorem box27121_0_gram4_run0_eq : (box27121_0_gram3_left.bind (run row27121Orientation.signs 2 0x80737340)) = box27121_0_gram4_run0 := by decide +kernel

private theorem box27121_0_gram4_run : box27121_0_gram3_left.bind (run row27121Orientation.signs 2 0x80737340) = box27121_0_gram4_run0 :=
  box27121_0_gram4_run0_eq

private def box27121_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram4_run0 0 0 4 7 (-158975936370151) false).map Grid.toRows)
private def box27121_0_gram4_left : Option (Grid 12) := box27121_0_gram4_leftRows.map Grid.ofRows
private theorem box27121_0_gram4_left_eq : splitChild? row27121Orientation.signs box27121_0_gram4_run0 0 0 4 7 (-158975936370151) false = box27121_0_gram4_left := by decide +kernel

private def box27121_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_0_gram4_run0 0 0 4 7 (-158975936370151) true).map Grid.toRows)
private def box27121_0_gram4_right : Option (Grid 12) := box27121_0_gram4_rightRows.map Grid.ofRows
private theorem box27121_0_gram4_right_eq : splitChild? row27121Orientation.signs box27121_0_gram4_run0 0 0 4 7 (-158975936370151) true = box27121_0_gram4_right := by decide +kernel

private def box27121_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram4_left.bind (run row27121Orientation.signs 19 0x807575a38053504154317350538785b6869575a38573b5325270327073505041b3a85497a873))).map Grid.toRows)
private def box27121_0_gram5_run0 : Option (Grid 12) := box27121_0_gram5_run0Rows.map Grid.ofRows
private theorem box27121_0_gram5_run0_eq : (box27121_0_gram4_left.bind (run row27121Orientation.signs 19 0x807575a38053504154317350538785b6869575a38573b5325270327073505041b3a85497a873)) = box27121_0_gram5_run0 := by decide +kernel

private theorem box27121_0_gram5_run : box27121_0_gram4_left.bind (run row27121Orientation.signs 19 0x807575a38053504154317350538785b6869575a38573b5325270327073505041b3a85497a873) = box27121_0_gram5_run0 :=
  box27121_0_gram5_run0_eq

def box27121_0_gram5 : Tree 12 := .close 19 0x807575a38053504154317350538785b6869575a38573b5325270327073505041b3a85497a873
private theorem box27121_0_gram5_checked : box27121_0_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27121_0_gram5_run (by decide +kernel)

private def box27121_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram4_right.bind (run row27121Orientation.signs 15 0x90747032749073509075504154705091327090755041504390a75497a974))).map Grid.toRows)
private def box27121_0_gram6_run0 : Option (Grid 12) := box27121_0_gram6_run0Rows.map Grid.ofRows
private theorem box27121_0_gram6_run0_eq : (box27121_0_gram4_right.bind (run row27121Orientation.signs 15 0x90747032749073509075504154705091327090755041504390a75497a974)) = box27121_0_gram6_run0 := by decide +kernel

private theorem box27121_0_gram6_run : box27121_0_gram4_right.bind (run row27121Orientation.signs 15 0x90747032749073509075504154705091327090755041504390a75497a974) = box27121_0_gram6_run0 :=
  box27121_0_gram6_run0_eq

def box27121_0_gram6 : Tree 12 := .close 15 0x90747032749073509075504154705091327090755041504390a75497a974
private theorem box27121_0_gram6_checked : box27121_0_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_0_gram6_run (by decide +kernel)

def box27121_0_gram4 : Tree 12 := .split 2 0x80737340 4 7 (-158975936370151) box27121_0_gram5 box27121_0_gram6
private theorem box27121_0_gram4_checked : box27121_0_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box27121_0_gram4_run box27121_0_gram4_left_eq box27121_0_gram4_right_eq box27121_0_gram5_checked box27121_0_gram6_checked

private def box27121_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram3_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320))).map Grid.toRows)
private def box27121_0_gram7_run0 : Option (Grid 12) := box27121_0_gram7_run0Rows.map Grid.ofRows
private theorem box27121_0_gram7_run0_eq : (box27121_0_gram3_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320)) = box27121_0_gram7_run0 := by decide +kernel

private theorem box27121_0_gram7_run : box27121_0_gram3_right.bind (run row27121Orientation.signs 13 0x872182307130213032a7732032a7719582733270734071307320) = box27121_0_gram7_run0 :=
  box27121_0_gram7_run0_eq

def box27121_0_gram7 : Tree 12 := .close 13 0x872182307130213032a7732032a7719582733270734071307320
private theorem box27121_0_gram7_checked : box27121_0_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27121_0_gram7_run (by decide +kernel)

def box27121_0_gram3 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box27121_0_gram4 box27121_0_gram7
private theorem box27121_0_gram3_checked : box27121_0_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27121_0_gram3_run box27121_0_gram3_left_eq box27121_0_gram3_right_eq box27121_0_gram4_checked box27121_0_gram7_checked

private def box27121_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_0_gram2_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974))).map Grid.toRows)
private def box27121_0_gram8_run0 : Option (Grid 12) := box27121_0_gram8_run0Rows.map Grid.ofRows
private theorem box27121_0_gram8_run0_eq : (box27121_0_gram2_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974)) = box27121_0_gram8_run0 := by decide +kernel

private theorem box27121_0_gram8_run : box27121_0_gram2_right.bind (run row27121Orientation.signs 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974) = box27121_0_gram8_run0 :=
  box27121_0_gram8_run0_eq

def box27121_0_gram8 : Tree 12 := .close 13 0xb230b3203210b3a8b042a8913240214042a7a29792b6b9a5a974
private theorem box27121_0_gram8_checked : box27121_0_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_0_gram8_run (by decide +kernel)

def box27121_0_gram2 : Tree 12 := .split 2 0xb0727320 4 7 (-113794553694856) box27121_0_gram3 box27121_0_gram8
private theorem box27121_0_gram2_checked : box27121_0_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_0_gram2_run box27121_0_gram2_left_eq box27121_0_gram2_right_eq box27121_0_gram3_checked box27121_0_gram8_checked

def box27121_0_gram0 : Tree 12 := .split 9 0xa2b742b650a3a953a053a043938190418531 0 7 (108883598559678) box27121_0_gram1 box27121_0_gram2
private theorem box27121_0_gram0_checked : box27121_0_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_0_start = true :=
  Tree.checkToFrom_split_eq box27121_0_gram0_run box27121_0_gram0_left_eq box27121_0_gram0_right_eq box27121_0_gram1_checked box27121_0_gram2_checked

def box27121_0 : CoherenceTree 12 := .box box27121_0_gram0

theorem box27121_0_checked : box27121_0.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27121_0_gram0)
    box27121_0_start_eq box27121_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

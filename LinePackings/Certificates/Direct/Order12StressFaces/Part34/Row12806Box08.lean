module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12806_8_start : Option (Grid 12) := box12806_8_startRows.map Grid.ofRows
private theorem box12806_8_start_eq : (some (angleStart row12806Pattern row12806Cuts (206743370393976, 207112806300908))) = box12806_8_start := by decide +kernel

private def box12806_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_start.bind (run row12806Orientation.signs 6 0x32102130321021303210b1a4))).map Grid.toRows)
private def box12806_8_gram0_run0 : Option (Grid 12) := box12806_8_gram0_run0Rows.map Grid.ofRows
private theorem box12806_8_gram0_run0_eq : (box12806_8_start.bind (run row12806Orientation.signs 6 0x32102130321021303210b1a4)) = box12806_8_gram0_run0 := by decide +kernel

private theorem box12806_8_gram0_run : box12806_8_start.bind (run row12806Orientation.signs 6 0x32102130321021303210b1a4) = box12806_8_gram0_run0 :=
  box12806_8_gram0_run0_eq

private def box12806_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram0_run0 0 0 3 11 (-114671920349500) false).map Grid.toRows)
private def box12806_8_gram0_left : Option (Grid 12) := box12806_8_gram0_leftRows.map Grid.ofRows
private theorem box12806_8_gram0_left_eq : splitChild? row12806Orientation.signs box12806_8_gram0_run0 0 0 3 11 (-114671920349500) false = box12806_8_gram0_left := by decide +kernel

private def box12806_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram0_run0 0 0 3 11 (-114671920349500) true).map Grid.toRows)
private def box12806_8_gram0_right : Option (Grid 12) := box12806_8_gram0_rightRows.map Grid.ofRows
private theorem box12806_8_gram0_right_eq : splitChild? row12806Orientation.signs box12806_8_gram0_run0 0 0 3 11 (-114671920349500) true = box12806_8_gram0_right := by decide +kernel

private theorem box12806_8_gram1_run : box12806_8_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram0_left

private def box12806_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram0_left 0 0 3 4 (113305408813951) false).map Grid.toRows)
private def box12806_8_gram1_left : Option (Grid 12) := box12806_8_gram1_leftRows.map Grid.ofRows
private theorem box12806_8_gram1_left_eq : splitChild? row12806Orientation.signs box12806_8_gram0_left 0 0 3 4 (113305408813951) false = box12806_8_gram1_left := by decide +kernel

private def box12806_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram0_left 0 0 3 4 (113305408813951) true).map Grid.toRows)
private def box12806_8_gram1_right : Option (Grid 12) := box12806_8_gram1_rightRows.map Grid.ofRows
private theorem box12806_8_gram1_right_eq : splitChild? row12806Orientation.signs box12806_8_gram0_left 0 0 3 4 (113305408813951) true = box12806_8_gram1_right := by decide +kernel

private theorem box12806_8_gram2_run : box12806_8_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram1_left

private def box12806_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram1_left 0 0 3 11 (-160892363325204) false).map Grid.toRows)
private def box12806_8_gram2_left : Option (Grid 12) := box12806_8_gram2_leftRows.map Grid.ofRows
private theorem box12806_8_gram2_left_eq : splitChild? row12806Orientation.signs box12806_8_gram1_left 0 0 3 11 (-160892363325204) false = box12806_8_gram2_left := by decide +kernel

private def box12806_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram1_left 0 0 3 11 (-160892363325204) true).map Grid.toRows)
private def box12806_8_gram2_right : Option (Grid 12) := box12806_8_gram2_rightRows.map Grid.ofRows
private theorem box12806_8_gram2_right_eq : splitChild? row12806Orientation.signs box12806_8_gram1_left 0 0 3 11 (-160892363325204) true = box12806_8_gram2_right := by decide +kernel

private theorem box12806_8_gram3_run : box12806_8_gram2_left.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram2_left :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram2_left

private def box12806_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram2_left 0 0 3 4 (67768221606021) false).map Grid.toRows)
private def box12806_8_gram3_left : Option (Grid 12) := box12806_8_gram3_leftRows.map Grid.ofRows
private theorem box12806_8_gram3_left_eq : splitChild? row12806Orientation.signs box12806_8_gram2_left 0 0 3 4 (67768221606021) false = box12806_8_gram3_left := by decide +kernel

private def box12806_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram2_left 0 0 3 4 (67768221606021) true).map Grid.toRows)
private def box12806_8_gram3_right : Option (Grid 12) := box12806_8_gram3_rightRows.map Grid.ofRows
private theorem box12806_8_gram3_right_eq : splitChild? row12806Orientation.signs box12806_8_gram2_left 0 0 3 4 (67768221606021) true = box12806_8_gram3_right := by decide +kernel

private def box12806_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram3_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_8_gram4_run0 : Option (Grid 12) := box12806_8_gram4_run0Rows.map Grid.ofRows
private theorem box12806_8_gram4_run0_eq : (box12806_8_gram3_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_8_gram4_run0 := by decide +kernel

private theorem box12806_8_gram4_run : box12806_8_gram3_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_8_gram4_run0 :=
  box12806_8_gram4_run0_eq

private def box12806_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram4_run0 0 0 3 11 (-184002584813056) false).map Grid.toRows)
private def box12806_8_gram4_left : Option (Grid 12) := box12806_8_gram4_leftRows.map Grid.ofRows
private theorem box12806_8_gram4_left_eq : splitChild? row12806Orientation.signs box12806_8_gram4_run0 0 0 3 11 (-184002584813056) false = box12806_8_gram4_left := by decide +kernel

private def box12806_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram4_run0 0 0 3 11 (-184002584813056) true).map Grid.toRows)
private def box12806_8_gram4_right : Option (Grid 12) := box12806_8_gram4_rightRows.map Grid.ofRows
private theorem box12806_8_gram4_right_eq : splitChild? row12806Orientation.signs box12806_8_gram4_run0 0 0 3 11 (-184002584813056) true = box12806_8_gram4_right := by decide +kernel

private def box12806_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram4_left.bind (run row12806Orientation.signs 20 0x87b1b74181b7b1a5a1b471b451b4b174517474b1b7a151ba51b4b183817374bab1a774b587b3b783))).map Grid.toRows)
private def box12806_8_gram5_run0 : Option (Grid 12) := box12806_8_gram5_run0Rows.map Grid.ofRows
private theorem box12806_8_gram5_run0_eq : (box12806_8_gram4_left.bind (run row12806Orientation.signs 20 0x87b1b74181b7b1a5a1b471b451b4b174517474b1b7a151ba51b4b183817374bab1a774b587b3b783)) = box12806_8_gram5_run0 := by decide +kernel

private theorem box12806_8_gram5_run : box12806_8_gram4_left.bind (run row12806Orientation.signs 20 0x87b1b74181b7b1a5a1b471b451b4b174517474b1b7a151ba51b4b183817374bab1a774b587b3b783) = box12806_8_gram5_run0 :=
  box12806_8_gram5_run0_eq

def box12806_8_gram5 : Tree 12 := .close 20 0x87b1b74181b7b1a5a1b471b451b4b174517474b1b7a151ba51b4b183817374bab1a774b587b3b783
private theorem box12806_8_gram5_checked : box12806_8_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_8_gram5_run (by decide +kernel)

private def box12806_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram4_right.bind (run row12806Orientation.signs 32 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1324042b5a15451b4b173b7a1b2a12130a154324042b551b4b173b7a1b2a153b4a154b183817353ba42baa3b751b487b3b173b7a1b2a151bab183814384b3b783))).map Grid.toRows)
private def box12806_8_gram6_run0 : Option (Grid 12) := box12806_8_gram6_run0Rows.map Grid.ofRows
private theorem box12806_8_gram6_run0_eq : (box12806_8_gram4_right.bind (run row12806Orientation.signs 32 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1324042b5a15451b4b173b7a1b2a12130a154324042b551b4b173b7a1b2a153b4a154b183817353ba42baa3b751b487b3b173b7a1b2a151bab183814384b3b783)) = box12806_8_gram6_run0 := by decide +kernel

private def box12806_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram6_run0.bind (run row12806Orientation.signs 32 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1))).map Grid.toRows)
private def box12806_8_gram6_run32 : Option (Grid 12) := box12806_8_gram6_run32Rows.map Grid.ofRows
private theorem box12806_8_gram6_run32_eq : (box12806_8_gram6_run0.bind (run row12806Orientation.signs 32 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1)) = box12806_8_gram6_run32 := by decide +kernel

private theorem box12806_8_gram6_run : box12806_8_gram4_right.bind (run row12806Orientation.signs 64 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1324042b5a15451b4b173b7a1b2a12130a154324042b551b4b173b7a1b2a153b4a154b183817353ba42baa3b751b487b3b173b7a1b2a151bab183814384b3b783) = box12806_8_gram6_run32 :=
  run_from_eq row12806Orientation.signs 32 32 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1324042b5a15451b4b173b7a1b2a12130a154324042b551b4b173b7a1b2a153b4a154b183817353ba42baa3b751b487b3b173b7a1b2a151bab183814384b3b783 box12806_8_gram6_run0_eq (box12806_8_gram6_run32_eq)

private def box12806_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram6_run32 0 0 3 4 (44999628002056) false).map Grid.toRows)
private def box12806_8_gram6_left : Option (Grid 12) := box12806_8_gram6_leftRows.map Grid.ofRows
private theorem box12806_8_gram6_left_eq : splitChild? row12806Orientation.signs box12806_8_gram6_run32 0 0 3 4 (44999628002056) false = box12806_8_gram6_left := by decide +kernel

private def box12806_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram6_run32 0 0 3 4 (44999628002056) true).map Grid.toRows)
private def box12806_8_gram6_right : Option (Grid 12) := box12806_8_gram6_rightRows.map Grid.ofRows
private theorem box12806_8_gram6_right_eq : splitChild? row12806Orientation.signs box12806_8_gram6_run32 0 0 3 4 (44999628002056) true = box12806_8_gram6_right := by decide +kernel

private def box12806_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram6_left.bind (run row12806Orientation.signs 28 0x327672b56395b254429342539543b243934295326532324093b863a79276b9859785a3b453b487b34253b94395436592b7a172a140313240))).map Grid.toRows)
private def box12806_8_gram7_run0 : Option (Grid 12) := box12806_8_gram7_run0Rows.map Grid.ofRows
private theorem box12806_8_gram7_run0_eq : (box12806_8_gram6_left.bind (run row12806Orientation.signs 28 0x327672b56395b254429342539543b243934295326532324093b863a79276b9859785a3b453b487b34253b94395436592b7a172a140313240)) = box12806_8_gram7_run0 := by decide +kernel

private theorem box12806_8_gram7_run : box12806_8_gram6_left.bind (run row12806Orientation.signs 28 0x327672b56395b254429342539543b243934295326532324093b863a79276b9859785a3b453b487b34253b94395436592b7a172a140313240) = box12806_8_gram7_run0 :=
  box12806_8_gram7_run0_eq

def box12806_8_gram7 : Tree 12 := .close 28 0x327672b56395b254429342539543b243934295326532324093b863a79276b9859785a3b453b487b34253b94395436592b7a172a140313240
private theorem box12806_8_gram7_checked : box12806_8_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12806_8_gram7_run (by decide +kernel)

private def box12806_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram6_right.bind (run row12806Orientation.signs 5 0x43204293324140312130))).map Grid.toRows)
private def box12806_8_gram8_run0 : Option (Grid 12) := box12806_8_gram8_run0Rows.map Grid.ofRows
private theorem box12806_8_gram8_run0_eq : (box12806_8_gram6_right.bind (run row12806Orientation.signs 5 0x43204293324140312130)) = box12806_8_gram8_run0 := by decide +kernel

private theorem box12806_8_gram8_run : box12806_8_gram6_right.bind (run row12806Orientation.signs 5 0x43204293324140312130) = box12806_8_gram8_run0 :=
  box12806_8_gram8_run0_eq

def box12806_8_gram8 : Tree 12 := .close 5 0x43204293324140312130
private theorem box12806_8_gram8_checked : box12806_8_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram8_run (by decide +kernel)

def box12806_8_gram6 : Tree 12 := .split 64 0x85b7927642b597859385a154b2a172a13240213075ba85b742b551b421b487b3b173b7a1b2a13240213042b5a154b2a13240213075ba42b551b4b173b7a1b2a1324042b5a15451b4b173b7a1b2a12130a154324042b551b4b173b7a1b2a153b4a154b183817353ba42baa3b751b487b3b173b7a1b2a151bab183814384b3b783 3 4 (44999628002056) box12806_8_gram7 box12806_8_gram8
private theorem box12806_8_gram6_checked : box12806_8_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_8_gram6_run box12806_8_gram6_left_eq box12806_8_gram6_right_eq box12806_8_gram7_checked box12806_8_gram8_checked

def box12806_8_gram4 : Tree 12 := .split 1 0x4031 3 11 (-184002584813056) box12806_8_gram5 box12806_8_gram6
private theorem box12806_8_gram4_checked : box12806_8_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram4_run box12806_8_gram4_left_eq box12806_8_gram4_right_eq box12806_8_gram5_checked box12806_8_gram6_checked

private def box12806_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_8_gram9_run0 : Option (Grid 12) := box12806_8_gram9_run0Rows.map Grid.ofRows
private theorem box12806_8_gram9_run0_eq : (box12806_8_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_8_gram9_run0 := by decide +kernel

private theorem box12806_8_gram9_run : box12806_8_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_8_gram9_run0 :=
  box12806_8_gram9_run0_eq

def box12806_8_gram9 : Tree 12 := .close 2 0x43204031
private theorem box12806_8_gram9_checked : box12806_8_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram9_run (by decide +kernel)

def box12806_8_gram3 : Tree 12 := .split 0 0x0 3 4 (67768221606021) box12806_8_gram4 box12806_8_gram9
private theorem box12806_8_gram3_checked : box12806_8_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram3_run box12806_8_gram3_left_eq box12806_8_gram3_right_eq box12806_8_gram4_checked box12806_8_gram9_checked

private theorem box12806_8_gram10_run : box12806_8_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram2_right

private def box12806_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram2_right 0 0 3 4 (67768221606021) false).map Grid.toRows)
private def box12806_8_gram10_left : Option (Grid 12) := box12806_8_gram10_leftRows.map Grid.ofRows
private theorem box12806_8_gram10_left_eq : splitChild? row12806Orientation.signs box12806_8_gram2_right 0 0 3 4 (67768221606021) false = box12806_8_gram10_left := by decide +kernel

private def box12806_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram2_right 0 0 3 4 (67768221606021) true).map Grid.toRows)
private def box12806_8_gram10_right : Option (Grid 12) := box12806_8_gram10_rightRows.map Grid.ofRows
private theorem box12806_8_gram10_right_eq : splitChild? row12806Orientation.signs box12806_8_gram2_right 0 0 3 4 (67768221606021) true = box12806_8_gram10_right := by decide +kernel

private def box12806_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram10_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031))).map Grid.toRows)
private def box12806_8_gram11_run0 : Option (Grid 12) := box12806_8_gram11_run0Rows.map Grid.ofRows
private theorem box12806_8_gram11_run0_eq : (box12806_8_gram10_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031)) = box12806_8_gram11_run0 := by decide +kernel

private theorem box12806_8_gram11_run : box12806_8_gram10_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031) = box12806_8_gram11_run0 :=
  box12806_8_gram11_run0_eq

private def box12806_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram11_run0 0 0 3 11 (-137782141837352) false).map Grid.toRows)
private def box12806_8_gram11_left : Option (Grid 12) := box12806_8_gram11_leftRows.map Grid.ofRows
private theorem box12806_8_gram11_left_eq : splitChild? row12806Orientation.signs box12806_8_gram11_run0 0 0 3 11 (-137782141837352) false = box12806_8_gram11_left := by decide +kernel

private def box12806_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram11_run0 0 0 3 11 (-137782141837352) true).map Grid.toRows)
private def box12806_8_gram11_right : Option (Grid 12) := box12806_8_gram11_rightRows.map Grid.ofRows
private theorem box12806_8_gram11_right_eq : splitChild? row12806Orientation.signs box12806_8_gram11_run0 0 0 3 11 (-137782141837352) true = box12806_8_gram11_right := by decide +kernel

private def box12806_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram11_left.bind (run row12806Orientation.signs 32 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b487b34253b243b7a132402130321021b4b18381734253b24332402130321042b5215487b3b7a1b2a142ba51b4b18385438143b2a151ba93b853b484b3b183b043))).map Grid.toRows)
private def box12806_8_gram12_run0 : Option (Grid 12) := box12806_8_gram12_run0Rows.map Grid.ofRows
private theorem box12806_8_gram12_run0_eq : (box12806_8_gram11_left.bind (run row12806Orientation.signs 32 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b487b34253b243b7a132402130321021b4b18381734253b24332402130321042b5215487b3b7a1b2a142ba51b4b18385438143b2a151ba93b853b484b3b183b043)) = box12806_8_gram12_run0 := by decide +kernel

private def box12806_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram12_run0.bind (run row12806Orientation.signs 32 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b4))).map Grid.toRows)
private def box12806_8_gram12_run32 : Option (Grid 12) := box12806_8_gram12_run32Rows.map Grid.ofRows
private theorem box12806_8_gram12_run32_eq : (box12806_8_gram12_run0.bind (run row12806Orientation.signs 32 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b4)) = box12806_8_gram12_run32 := by decide +kernel

private def box12806_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram12_run32.bind (run row12806Orientation.signs 19 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b1432132402130))).map Grid.toRows)
private def box12806_8_gram12_run64 : Option (Grid 12) := box12806_8_gram12_run64Rows.map Grid.ofRows
private theorem box12806_8_gram12_run64_eq : (box12806_8_gram12_run32.bind (run row12806Orientation.signs 19 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b1432132402130)) = box12806_8_gram12_run64 := by decide +kernel

private theorem box12806_8_gram12_run : box12806_8_gram11_left.bind (run row12806Orientation.signs 83 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b487b34253b243b7a132402130321021b4b18381734253b24332402130321042b5215487b3b7a1b2a142ba51b4b18385438143b2a151ba93b853b484b3b183b043) = box12806_8_gram12_run64 :=
  run_from_eq row12806Orientation.signs 32 51 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b487b34253b243b7a132402130321021b4b18381734253b24332402130321042b5215487b3b7a1b2a142ba51b4b18385438143b2a151ba93b853b484b3b183b043 box12806_8_gram12_run0_eq (run_from_eq row12806Orientation.signs 32 19 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b4 box12806_8_gram12_run32_eq (box12806_8_gram12_run64_eq))

private def box12806_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram12_run64 0 0 3 4 (43963632349321) false).map Grid.toRows)
private def box12806_8_gram12_left : Option (Grid 12) := box12806_8_gram12_leftRows.map Grid.ofRows
private theorem box12806_8_gram12_left_eq : splitChild? row12806Orientation.signs box12806_8_gram12_run64 0 0 3 4 (43963632349321) false = box12806_8_gram12_left := by decide +kernel

private def box12806_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram12_run64 0 0 3 4 (43963632349321) true).map Grid.toRows)
private def box12806_8_gram12_right : Option (Grid 12) := box12806_8_gram12_rightRows.map Grid.ofRows
private theorem box12806_8_gram12_right_eq : splitChild? row12806Orientation.signs box12806_8_gram12_run64 0 0 3 4 (43963632349321) true = box12806_8_gram12_right := by decide +kernel

private def box12806_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram12_left.bind (run row12806Orientation.signs 32 0x43a24392a37272a193b832a721a772969276a2b5a15497534253b9439543b2439243a34272a13240213093b8a2b542b59385a3b453b451b421b4a154b943b243b14240b1403132402130))).map Grid.toRows)
private def box12806_8_gram13_run0 : Option (Grid 12) := box12806_8_gram13_run0Rows.map Grid.ofRows
private theorem box12806_8_gram13_run0_eq : (box12806_8_gram12_left.bind (run row12806Orientation.signs 32 0x43a24392a37272a193b832a721a772969276a2b5a15497534253b9439543b2439243a34272a13240213093b8a2b542b59385a3b453b451b421b4a154b943b243b14240b1403132402130)) = box12806_8_gram13_run0 := by decide +kernel

private def box12806_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram13_run0.bind (run row12806Orientation.signs 5 0x43a24392a37272a193b8))).map Grid.toRows)
private def box12806_8_gram13_run32 : Option (Grid 12) := box12806_8_gram13_run32Rows.map Grid.ofRows
private theorem box12806_8_gram13_run32_eq : (box12806_8_gram13_run0.bind (run row12806Orientation.signs 5 0x43a24392a37272a193b8)) = box12806_8_gram13_run32 := by decide +kernel

private theorem box12806_8_gram13_run : box12806_8_gram12_left.bind (run row12806Orientation.signs 37 0x43a24392a37272a193b832a721a772969276a2b5a15497534253b9439543b2439243a34272a13240213093b8a2b542b59385a3b453b451b421b4a154b943b243b14240b1403132402130) = box12806_8_gram13_run32 :=
  run_from_eq row12806Orientation.signs 32 5 0x43a24392a37272a193b832a721a772969276a2b5a15497534253b9439543b2439243a34272a13240213093b8a2b542b59385a3b453b451b421b4a154b943b243b14240b1403132402130 box12806_8_gram13_run0_eq (box12806_8_gram13_run32_eq)

def box12806_8_gram13 : Tree 12 := .close 37 0x43a24392a37272a193b832a721a772969276a2b5a15497534253b9439543b2439243a34272a13240213093b8a2b542b59385a3b453b451b421b4a154b943b243b14240b1403132402130
private theorem box12806_8_gram13_checked : box12806_8_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box12806_8_gram13_run (by decide +kernel)

private def box12806_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram12_right.bind (run row12806Orientation.signs 17 0xa073a342a042703272a142314031324021304320a3b4a04142314031432132402130))).map Grid.toRows)
private def box12806_8_gram14_run0 : Option (Grid 12) := box12806_8_gram14_run0Rows.map Grid.ofRows
private theorem box12806_8_gram14_run0_eq : (box12806_8_gram12_right.bind (run row12806Orientation.signs 17 0xa073a342a042703272a142314031324021304320a3b4a04142314031432132402130)) = box12806_8_gram14_run0 := by decide +kernel

private theorem box12806_8_gram14_run : box12806_8_gram12_right.bind (run row12806Orientation.signs 17 0xa073a342a042703272a142314031324021304320a3b4a04142314031432132402130) = box12806_8_gram14_run0 :=
  box12806_8_gram14_run0_eq

def box12806_8_gram14 : Tree 12 := .close 17 0xa073a342a042703272a142314031324021304320a3b4a04142314031432132402130
private theorem box12806_8_gram14_checked : box12806_8_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram14_run (by decide +kernel)

def box12806_8_gram12 : Tree 12 := .split 83 0x42b5938553b451b4b243b142b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b143213240213042b521b4b243b04240b1324042b5b243b04240b1324042b5b243b04240b13210b243b043b0422130321085b742b521b487b34253b243b7a132402130321021b4b18381734253b24332402130321042b5215487b3b7a1b2a142ba51b4b18385438143b2a151ba93b853b484b3b183b043 3 4 (43963632349321) box12806_8_gram13 box12806_8_gram14
private theorem box12806_8_gram12_checked : box12806_8_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram12_run box12806_8_gram12_left_eq box12806_8_gram12_right_eq box12806_8_gram13_checked box12806_8_gram14_checked

private def box12806_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram11_right.bind (run row12806Orientation.signs 32 0x10b440b3b043b04242b1b2414031432140212130321032b421b4b1834253b24332402130321042b5215481b38173b2a142ba51b487b3b1838143b7a1b2a151ba53b484b3b183))).map Grid.toRows)
private def box12806_8_gram15_run0 : Option (Grid 12) := box12806_8_gram15_run0Rows.map Grid.ofRows
private theorem box12806_8_gram15_run0_eq : (box12806_8_gram11_right.bind (run row12806Orientation.signs 32 0x10b440b3b043b04242b1b2414031432140212130321032b421b4b1834253b24332402130321042b5215481b38173b2a142ba51b487b3b1838143b7a1b2a151ba53b484b3b183)) = box12806_8_gram15_run0 := by decide +kernel

private def box12806_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram15_run0.bind (run row12806Orientation.signs 3 0x10b440b3b043))).map Grid.toRows)
private def box12806_8_gram15_run32 : Option (Grid 12) := box12806_8_gram15_run32Rows.map Grid.ofRows
private theorem box12806_8_gram15_run32_eq : (box12806_8_gram15_run0.bind (run row12806Orientation.signs 3 0x10b440b3b043)) = box12806_8_gram15_run32 := by decide +kernel

private theorem box12806_8_gram15_run : box12806_8_gram11_right.bind (run row12806Orientation.signs 35 0x10b440b3b043b04242b1b2414031432140212130321032b421b4b1834253b24332402130321042b5215481b38173b2a142ba51b487b3b1838143b7a1b2a151ba53b484b3b183) = box12806_8_gram15_run32 :=
  run_from_eq row12806Orientation.signs 32 3 0x10b440b3b043b04242b1b2414031432140212130321032b421b4b1834253b24332402130321042b5215481b38173b2a142ba51b487b3b1838143b7a1b2a151ba53b484b3b183 box12806_8_gram15_run0_eq (box12806_8_gram15_run32_eq)

def box12806_8_gram15 : Tree 12 := .close 35 0x10b440b3b043b04242b1b2414031432140212130321032b421b4b1834253b24332402130321042b5215481b38173b2a142ba51b487b3b1838143b7a1b2a151ba53b484b3b183
private theorem box12806_8_gram15_checked : box12806_8_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram15_run (by decide +kernel)

def box12806_8_gram11 : Tree 12 := .split 5 0x814353baa3b484b34031 3 11 (-137782141837352) box12806_8_gram12 box12806_8_gram15
private theorem box12806_8_gram11_checked : box12806_8_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram11_run box12806_8_gram11_left_eq box12806_8_gram11_right_eq box12806_8_gram12_checked box12806_8_gram15_checked

private def box12806_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram10_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_8_gram16_run0 : Option (Grid 12) := box12806_8_gram16_run0Rows.map Grid.ofRows
private theorem box12806_8_gram16_run0_eq : (box12806_8_gram10_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_8_gram16_run0 := by decide +kernel

private theorem box12806_8_gram16_run : box12806_8_gram10_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_8_gram16_run0 :=
  box12806_8_gram16_run0_eq

def box12806_8_gram16 : Tree 12 := .close 2 0x43204031
private theorem box12806_8_gram16_checked : box12806_8_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram16_run (by decide +kernel)

def box12806_8_gram10 : Tree 12 := .split 0 0x0 3 4 (67768221606021) box12806_8_gram11 box12806_8_gram16
private theorem box12806_8_gram10_checked : box12806_8_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_8_gram10_run box12806_8_gram10_left_eq box12806_8_gram10_right_eq box12806_8_gram11_checked box12806_8_gram16_checked

def box12806_8_gram2 : Tree 12 := .split 0 0x0 3 11 (-160892363325204) box12806_8_gram3 box12806_8_gram10
private theorem box12806_8_gram2_checked : box12806_8_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram2_run box12806_8_gram2_left_eq box12806_8_gram2_right_eq box12806_8_gram3_checked box12806_8_gram10_checked

private def box12806_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_8_gram17_run0 : Option (Grid 12) := box12806_8_gram17_run0Rows.map Grid.ofRows
private theorem box12806_8_gram17_run0_eq : (box12806_8_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_8_gram17_run0 := by decide +kernel

private theorem box12806_8_gram17_run : box12806_8_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_8_gram17_run0 :=
  box12806_8_gram17_run0_eq

def box12806_8_gram17 : Tree 12 := .close 1 0x3041
private theorem box12806_8_gram17_checked : box12806_8_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram17_run (by decide +kernel)

def box12806_8_gram1 : Tree 12 := .split 0 0x0 3 4 (113305408813951) box12806_8_gram2 box12806_8_gram17
private theorem box12806_8_gram1_checked : box12806_8_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram1_run box12806_8_gram1_left_eq box12806_8_gram1_right_eq box12806_8_gram2_checked box12806_8_gram17_checked

private def box12806_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram0_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_8_gram18_run0 : Option (Grid 12) := box12806_8_gram18_run0Rows.map Grid.ofRows
private theorem box12806_8_gram18_run0_eq : (box12806_8_gram0_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_8_gram18_run0 := by decide +kernel

private theorem box12806_8_gram18_run : box12806_8_gram0_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_8_gram18_run0 :=
  box12806_8_gram18_run0_eq

private def box12806_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram18_run0 0 0 3 4 (108784367391895) false).map Grid.toRows)
private def box12806_8_gram18_left : Option (Grid 12) := box12806_8_gram18_leftRows.map Grid.ofRows
private theorem box12806_8_gram18_left_eq : splitChild? row12806Orientation.signs box12806_8_gram18_run0 0 0 3 4 (108784367391895) false = box12806_8_gram18_left := by decide +kernel

private def box12806_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram18_run0 0 0 3 4 (108784367391895) true).map Grid.toRows)
private def box12806_8_gram18_right : Option (Grid 12) := box12806_8_gram18_rightRows.map Grid.ofRows
private theorem box12806_8_gram18_right_eq : splitChild? row12806Orientation.signs box12806_8_gram18_run0 0 0 3 4 (108784367391895) true = box12806_8_gram18_right := by decide +kernel

private theorem box12806_8_gram19_run : box12806_8_gram18_left.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram18_left :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram18_left

private def box12806_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram18_left 0 0 3 11 (-68451477373796) false).map Grid.toRows)
private def box12806_8_gram19_left : Option (Grid 12) := box12806_8_gram19_leftRows.map Grid.ofRows
private theorem box12806_8_gram19_left_eq : splitChild? row12806Orientation.signs box12806_8_gram18_left 0 0 3 11 (-68451477373796) false = box12806_8_gram19_left := by decide +kernel

private def box12806_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram18_left 0 0 3 11 (-68451477373796) true).map Grid.toRows)
private def box12806_8_gram19_right : Option (Grid 12) := box12806_8_gram19_rightRows.map Grid.ofRows
private theorem box12806_8_gram19_right_eq : splitChild? row12806Orientation.signs box12806_8_gram18_left 0 0 3 11 (-68451477373796) true = box12806_8_gram19_right := by decide +kernel

private def box12806_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_8_gram20_run0 : Option (Grid 12) := box12806_8_gram20_run0Rows.map Grid.ofRows
private theorem box12806_8_gram20_run0_eq : (box12806_8_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_8_gram20_run0 := by decide +kernel

private theorem box12806_8_gram20_run : box12806_8_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_8_gram20_run0 :=
  box12806_8_gram20_run0_eq

private def box12806_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram20_run0 0 0 3 4 (65507700894993) false).map Grid.toRows)
private def box12806_8_gram20_left : Option (Grid 12) := box12806_8_gram20_leftRows.map Grid.ofRows
private theorem box12806_8_gram20_left_eq : splitChild? row12806Orientation.signs box12806_8_gram20_run0 0 0 3 4 (65507700894993) false = box12806_8_gram20_left := by decide +kernel

private def box12806_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram20_run0 0 0 3 4 (65507700894993) true).map Grid.toRows)
private def box12806_8_gram20_right : Option (Grid 12) := box12806_8_gram20_rightRows.map Grid.ofRows
private theorem box12806_8_gram20_right_eq : splitChild? row12806Orientation.signs box12806_8_gram20_run0 0 0 3 4 (65507700894993) true = box12806_8_gram20_right := by decide +kernel

private def box12806_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram20_left.bind (run row12806Orientation.signs 4 0x814384b3a0414031))).map Grid.toRows)
private def box12806_8_gram21_run0 : Option (Grid 12) := box12806_8_gram21_run0Rows.map Grid.ofRows
private theorem box12806_8_gram21_run0_eq : (box12806_8_gram20_left.bind (run row12806Orientation.signs 4 0x814384b3a0414031)) = box12806_8_gram21_run0 := by decide +kernel

private theorem box12806_8_gram21_run : box12806_8_gram20_left.bind (run row12806Orientation.signs 4 0x814384b3a0414031) = box12806_8_gram21_run0 :=
  box12806_8_gram21_run0_eq

private def box12806_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram21_run0 0 0 3 11 (-91561698861648) false).map Grid.toRows)
private def box12806_8_gram21_left : Option (Grid 12) := box12806_8_gram21_leftRows.map Grid.ofRows
private theorem box12806_8_gram21_left_eq : splitChild? row12806Orientation.signs box12806_8_gram21_run0 0 0 3 11 (-91561698861648) false = box12806_8_gram21_left := by decide +kernel

private def box12806_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram21_run0 0 0 3 11 (-91561698861648) true).map Grid.toRows)
private def box12806_8_gram21_right : Option (Grid 12) := box12806_8_gram21_rightRows.map Grid.ofRows
private theorem box12806_8_gram21_right_eq : splitChild? row12806Orientation.signs box12806_8_gram21_run0 0 0 3 11 (-91561698861648) true = box12806_8_gram21_right := by decide +kernel

private def box12806_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b4b243324042b5b2a142bab1838143b2a184b3b183))).map Grid.toRows)
private def box12806_8_gram22_run0 : Option (Grid 12) := box12806_8_gram22_run0Rows.map Grid.ofRows
private theorem box12806_8_gram22_run0_eq : (box12806_8_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b4b243324042b5b2a142bab1838143b2a184b3b183)) = box12806_8_gram22_run0 := by decide +kernel

private theorem box12806_8_gram22_run : box12806_8_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b4b243324042b5b2a142bab1838143b2a184b3b183) = box12806_8_gram22_run0 :=
  box12806_8_gram22_run0_eq

def box12806_8_gram22 : Tree 12 := .close 13 0x312032b421b4b243324042b5b2a142bab1838143b2a184b3b183
private theorem box12806_8_gram22_checked : box12806_8_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box12806_8_gram22_run (by decide +kernel)

private def box12806_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram21_right.bind (run row12806Orientation.signs 17 0x312032b421544253321042ba51b4b1838143b2a121a051ba53b4a0b484b3b183b043))).map Grid.toRows)
private def box12806_8_gram23_run0 : Option (Grid 12) := box12806_8_gram23_run0Rows.map Grid.ofRows
private theorem box12806_8_gram23_run0_eq : (box12806_8_gram21_right.bind (run row12806Orientation.signs 17 0x312032b421544253321042ba51b4b1838143b2a121a051ba53b4a0b484b3b183b043)) = box12806_8_gram23_run0 := by decide +kernel

private theorem box12806_8_gram23_run : box12806_8_gram21_right.bind (run row12806Orientation.signs 17 0x312032b421544253321042ba51b4b1838143b2a121a051ba53b4a0b484b3b183b043) = box12806_8_gram23_run0 :=
  box12806_8_gram23_run0_eq

def box12806_8_gram23 : Tree 12 := .close 17 0x312032b421544253321042ba51b4b1838143b2a121a051ba53b4a0b484b3b183b043
private theorem box12806_8_gram23_checked : box12806_8_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram23_run (by decide +kernel)

def box12806_8_gram21 : Tree 12 := .split 4 0x814384b3a0414031 3 11 (-91561698861648) box12806_8_gram22 box12806_8_gram23
private theorem box12806_8_gram21_checked : box12806_8_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram21_run box12806_8_gram21_left_eq box12806_8_gram21_right_eq box12806_8_gram22_checked box12806_8_gram23_checked

private def box12806_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram20_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_8_gram24_run0 : Option (Grid 12) := box12806_8_gram24_run0Rows.map Grid.ofRows
private theorem box12806_8_gram24_run0_eq : (box12806_8_gram20_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_8_gram24_run0 := by decide +kernel

private theorem box12806_8_gram24_run : box12806_8_gram20_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_8_gram24_run0 :=
  box12806_8_gram24_run0_eq

def box12806_8_gram24 : Tree 12 := .close 2 0x43204031
private theorem box12806_8_gram24_checked : box12806_8_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram24_run (by decide +kernel)

def box12806_8_gram20 : Tree 12 := .split 2 0x53baa3b4 3 4 (65507700894993) box12806_8_gram21 box12806_8_gram24
private theorem box12806_8_gram20_checked : box12806_8_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram20_run box12806_8_gram20_left_eq box12806_8_gram20_right_eq box12806_8_gram21_checked box12806_8_gram24_checked

private theorem box12806_8_gram25_run : box12806_8_gram19_right.bind (run row12806Orientation.signs 0 0x0) = box12806_8_gram19_right :=
  run_from_zero row12806Orientation.signs 0 box12806_8_gram19_right

private def box12806_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram19_right 0 0 3 4 (65507700894993) false).map Grid.toRows)
private def box12806_8_gram25_left : Option (Grid 12) := box12806_8_gram25_leftRows.map Grid.ofRows
private theorem box12806_8_gram25_left_eq : splitChild? row12806Orientation.signs box12806_8_gram19_right 0 0 3 4 (65507700894993) false = box12806_8_gram25_left := by decide +kernel

private def box12806_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_8_gram19_right 0 0 3 4 (65507700894993) true).map Grid.toRows)
private def box12806_8_gram25_right : Option (Grid 12) := box12806_8_gram25_rightRows.map Grid.ofRows
private theorem box12806_8_gram25_right_eq : splitChild? row12806Orientation.signs box12806_8_gram19_right 0 0 3 4 (65507700894993) true = box12806_8_gram25_right := by decide +kernel

private def box12806_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram25_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031))).map Grid.toRows)
private def box12806_8_gram26_run0 : Option (Grid 12) := box12806_8_gram26_run0Rows.map Grid.ofRows
private theorem box12806_8_gram26_run0_eq : (box12806_8_gram25_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031)) = box12806_8_gram26_run0 := by decide +kernel

private theorem box12806_8_gram26_run : box12806_8_gram25_left.bind (run row12806Orientation.signs 7 0xb432324042b5b24342bab2434031) = box12806_8_gram26_run0 :=
  box12806_8_gram26_run0_eq

def box12806_8_gram26 : Tree 12 := .close 7 0xb432324042b5b24342bab2434031
private theorem box12806_8_gram26_checked : box12806_8_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12806_8_gram26_run (by decide +kernel)

private def box12806_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram25_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031))).map Grid.toRows)
private def box12806_8_gram27_run0 : Option (Grid 12) := box12806_8_gram27_run0Rows.map Grid.ofRows
private theorem box12806_8_gram27_run0_eq : (box12806_8_gram25_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031)) = box12806_8_gram27_run0 := by decide +kernel

private theorem box12806_8_gram27_run : box12806_8_gram25_right.bind (run row12806Orientation.signs 5 0x10b440b3b043b0414031) = box12806_8_gram27_run0 :=
  box12806_8_gram27_run0_eq

def box12806_8_gram27 : Tree 12 := .close 5 0x10b440b3b043b0414031
private theorem box12806_8_gram27_checked : box12806_8_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram27_run (by decide +kernel)

def box12806_8_gram25 : Tree 12 := .split 0 0x0 3 4 (65507700894993) box12806_8_gram26 box12806_8_gram27
private theorem box12806_8_gram25_checked : box12806_8_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box12806_8_gram25_run box12806_8_gram25_left_eq box12806_8_gram25_right_eq box12806_8_gram26_checked box12806_8_gram27_checked

def box12806_8_gram19 : Tree 12 := .split 0 0x0 3 11 (-68451477373796) box12806_8_gram20 box12806_8_gram25
private theorem box12806_8_gram19_checked : box12806_8_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box12806_8_gram19_run box12806_8_gram19_left_eq box12806_8_gram19_right_eq box12806_8_gram20_checked box12806_8_gram25_checked

private def box12806_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_8_gram18_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_8_gram28_run0 : Option (Grid 12) := box12806_8_gram28_run0Rows.map Grid.ofRows
private theorem box12806_8_gram28_run0_eq : (box12806_8_gram18_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_8_gram28_run0 := by decide +kernel

private theorem box12806_8_gram28_run : box12806_8_gram18_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_8_gram28_run0 :=
  box12806_8_gram28_run0_eq

def box12806_8_gram28 : Tree 12 := .close 1 0x3041
private theorem box12806_8_gram28_checked : box12806_8_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box12806_8_gram28_run (by decide +kernel)

def box12806_8_gram18 : Tree 12 := .split 1 0xb083 3 4 (108784367391895) box12806_8_gram19 box12806_8_gram28
private theorem box12806_8_gram18_checked : box12806_8_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_8_gram18_run box12806_8_gram18_left_eq box12806_8_gram18_right_eq box12806_8_gram19_checked box12806_8_gram28_checked

def box12806_8_gram0 : Tree 12 := .split 6 0x32102130321021303210b1a4 3 11 (-114671920349500) box12806_8_gram1 box12806_8_gram18
private theorem box12806_8_gram0_checked : box12806_8_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_8_start = true :=
  Tree.checkToFrom_split_eq box12806_8_gram0_run box12806_8_gram0_left_eq box12806_8_gram0_right_eq box12806_8_gram1_checked box12806_8_gram18_checked

def box12806_8 : CoherenceTree 12 := .box box12806_8_gram0

theorem box12806_8_checked : box12806_8.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12806_8_gram0)
    box12806_8_start_eq box12806_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

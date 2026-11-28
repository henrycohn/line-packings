module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12806_9_start : Option (Grid 12) := box12806_9_startRows.map Grid.ofRows
private theorem box12806_9_start_eq : (some (angleStart row12806Pattern row12806Cuts (207112806300908, 207482242207841))) = box12806_9_start := by decide +kernel

private def box12806_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_start.bind (run row12806Orientation.signs 6 0x321021303210b1a421303210))).map Grid.toRows)
private def box12806_9_gram0_run0 : Option (Grid 12) := box12806_9_gram0_run0Rows.map Grid.ofRows
private theorem box12806_9_gram0_run0_eq : (box12806_9_start.bind (run row12806Orientation.signs 6 0x321021303210b1a421303210)) = box12806_9_gram0_run0 := by decide +kernel

private theorem box12806_9_gram0_run : box12806_9_start.bind (run row12806Orientation.signs 6 0x321021303210b1a421303210) = box12806_9_gram0_run0 :=
  box12806_9_gram0_run0_eq

private def box12806_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram0_run0 0 0 3 11 (-115399824534878) false).map Grid.toRows)
private def box12806_9_gram0_left : Option (Grid 12) := box12806_9_gram0_leftRows.map Grid.ofRows
private theorem box12806_9_gram0_left_eq : splitChild? row12806Orientation.signs box12806_9_gram0_run0 0 0 3 11 (-115399824534878) false = box12806_9_gram0_left := by decide +kernel

private def box12806_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram0_run0 0 0 3 11 (-115399824534878) true).map Grid.toRows)
private def box12806_9_gram0_right : Option (Grid 12) := box12806_9_gram0_rightRows.map Grid.ofRows
private theorem box12806_9_gram0_right_eq : splitChild? row12806Orientation.signs box12806_9_gram0_run0 0 0 3 11 (-115399824534878) true = box12806_9_gram0_right := by decide +kernel

private theorem box12806_9_gram1_run : box12806_9_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_9_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_9_gram0_left

private def box12806_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram0_left 0 0 3 4 (113417175218204) false).map Grid.toRows)
private def box12806_9_gram1_left : Option (Grid 12) := box12806_9_gram1_leftRows.map Grid.ofRows
private theorem box12806_9_gram1_left_eq : splitChild? row12806Orientation.signs box12806_9_gram0_left 0 0 3 4 (113417175218204) false = box12806_9_gram1_left := by decide +kernel

private def box12806_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram0_left 0 0 3 4 (113417175218204) true).map Grid.toRows)
private def box12806_9_gram1_right : Option (Grid 12) := box12806_9_gram1_rightRows.map Grid.ofRows
private theorem box12806_9_gram1_right_eq : splitChild? row12806Orientation.signs box12806_9_gram0_left 0 0 3 4 (113417175218204) true = box12806_9_gram1_right := by decide +kernel

private theorem box12806_9_gram2_run : box12806_9_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_9_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_9_gram1_left

private def box12806_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram1_left 0 0 3 11 (-161441033371360) false).map Grid.toRows)
private def box12806_9_gram2_left : Option (Grid 12) := box12806_9_gram2_leftRows.map Grid.ofRows
private theorem box12806_9_gram2_left_eq : splitChild? row12806Orientation.signs box12806_9_gram1_left 0 0 3 11 (-161441033371360) false = box12806_9_gram2_left := by decide +kernel

private def box12806_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram1_left 0 0 3 11 (-161441033371360) true).map Grid.toRows)
private def box12806_9_gram2_right : Option (Grid 12) := box12806_9_gram2_rightRows.map Grid.ofRows
private theorem box12806_9_gram2_right_eq : splitChild? row12806Orientation.signs box12806_9_gram1_left 0 0 3 11 (-161441033371360) true = box12806_9_gram2_right := by decide +kernel

private theorem box12806_9_gram3_run : box12806_9_gram2_left.bind (run row12806Orientation.signs 0 0x0) = box12806_9_gram2_left :=
  run_from_zero row12806Orientation.signs 0 box12806_9_gram2_left

private def box12806_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram2_left 0 0 3 4 (68367291040059) false).map Grid.toRows)
private def box12806_9_gram3_left : Option (Grid 12) := box12806_9_gram3_leftRows.map Grid.ofRows
private theorem box12806_9_gram3_left_eq : splitChild? row12806Orientation.signs box12806_9_gram2_left 0 0 3 4 (68367291040059) false = box12806_9_gram3_left := by decide +kernel

private def box12806_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram2_left 0 0 3 4 (68367291040059) true).map Grid.toRows)
private def box12806_9_gram3_right : Option (Grid 12) := box12806_9_gram3_rightRows.map Grid.ofRows
private theorem box12806_9_gram3_right_eq : splitChild? row12806Orientation.signs box12806_9_gram2_left 0 0 3 4 (68367291040059) true = box12806_9_gram3_right := by decide +kernel

private def box12806_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram3_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_9_gram4_run0 : Option (Grid 12) := box12806_9_gram4_run0Rows.map Grid.ofRows
private theorem box12806_9_gram4_run0_eq : (box12806_9_gram3_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_9_gram4_run0 := by decide +kernel

private theorem box12806_9_gram4_run : box12806_9_gram3_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_9_gram4_run0 :=
  box12806_9_gram4_run0_eq

private def box12806_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram4_run0 0 0 3 11 (-184461637789601) false).map Grid.toRows)
private def box12806_9_gram4_left : Option (Grid 12) := box12806_9_gram4_leftRows.map Grid.ofRows
private theorem box12806_9_gram4_left_eq : splitChild? row12806Orientation.signs box12806_9_gram4_run0 0 0 3 11 (-184461637789601) false = box12806_9_gram4_left := by decide +kernel

private def box12806_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram4_run0 0 0 3 11 (-184461637789601) true).map Grid.toRows)
private def box12806_9_gram4_right : Option (Grid 12) := box12806_9_gram4_rightRows.map Grid.ofRows
private theorem box12806_9_gram4_right_eq : splitChild? row12806Orientation.signs box12806_9_gram4_run0 0 0 3 11 (-184461637789601) true = box12806_9_gram4_right := by decide +kernel

private def box12806_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram4_left.bind (run row12806Orientation.signs 16 0xb741b18374b181b771b4b17487b374b1b7a1b183814374bab1a774b584b3b783))).map Grid.toRows)
private def box12806_9_gram5_run0 : Option (Grid 12) := box12806_9_gram5_run0Rows.map Grid.ofRows
private theorem box12806_9_gram5_run0_eq : (box12806_9_gram4_left.bind (run row12806Orientation.signs 16 0xb741b18374b181b771b4b17487b374b1b7a1b183814374bab1a774b584b3b783)) = box12806_9_gram5_run0 := by decide +kernel

private theorem box12806_9_gram5_run : box12806_9_gram4_left.bind (run row12806Orientation.signs 16 0xb741b18374b181b771b4b17487b374b1b7a1b183814374bab1a774b584b3b783) = box12806_9_gram5_run0 :=
  box12806_9_gram5_run0_eq

def box12806_9_gram5 : Tree 12 := .close 16 0xb741b18374b181b771b4b17487b374b1b7a1b183814374bab1a774b584b3b783
private theorem box12806_9_gram5_checked : box12806_9_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12806_9_gram5_run (by decide +kernel)

private def box12806_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram4_right.bind (run row12806Orientation.signs 32 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b487b3b173b7a1324042b5a15451b4b173b7a1a15475ba42ba51b4b173b7a1b2a153b4a154b183817353baa3b751b487b3b173b7a151bab183814393b884b3b783))).map Grid.toRows)
private def box12806_9_gram6_run0 : Option (Grid 12) := box12806_9_gram6_run0Rows.map Grid.ofRows
private theorem box12806_9_gram6_run0_eq : (box12806_9_gram4_right.bind (run row12806Orientation.signs 32 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b487b3b173b7a1324042b5a15451b4b173b7a1a15475ba42ba51b4b173b7a1b2a153b4a154b183817353baa3b751b487b3b173b7a151bab183814393b884b3b783)) = box12806_9_gram6_run0 := by decide +kernel

private def box12806_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram6_run0.bind (run row12806Orientation.signs 16 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b4))).map Grid.toRows)
private def box12806_9_gram6_run32 : Option (Grid 12) := box12806_9_gram6_run32Rows.map Grid.ofRows
private theorem box12806_9_gram6_run32_eq : (box12806_9_gram6_run0.bind (run row12806Orientation.signs 16 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b4)) = box12806_9_gram6_run32 := by decide +kernel

private theorem box12806_9_gram6_run : box12806_9_gram4_right.bind (run row12806Orientation.signs 48 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b487b3b173b7a1324042b5a15451b4b173b7a1a15475ba42ba51b4b173b7a1b2a153b4a154b183817353baa3b751b487b3b173b7a151bab183814393b884b3b783) = box12806_9_gram6_run32 :=
  run_from_eq row12806Orientation.signs 32 16 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b487b3b173b7a1324042b5a15451b4b173b7a1a15475ba42ba51b4b173b7a1b2a153b4a154b183817353baa3b751b487b3b173b7a151bab183814393b884b3b783 box12806_9_gram6_run0_eq (box12806_9_gram6_run32_eq)

private def box12806_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram6_run32 0 0 3 4 (45842348950986) false).map Grid.toRows)
private def box12806_9_gram6_left : Option (Grid 12) := box12806_9_gram6_leftRows.map Grid.ofRows
private theorem box12806_9_gram6_left_eq : splitChild? row12806Orientation.signs box12806_9_gram6_run32 0 0 3 4 (45842348950986) false = box12806_9_gram6_left := by decide +kernel

private def box12806_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram6_run32 0 0 3 4 (45842348950986) true).map Grid.toRows)
private def box12806_9_gram6_right : Option (Grid 12) := box12806_9_gram6_rightRows.map Grid.ofRows
private theorem box12806_9_gram6_right_eq : splitChild? row12806Orientation.signs box12806_9_gram6_run32 0 0 3 4 (45842348950986) true = box12806_9_gram6_right := by decide +kernel

private def box12806_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram6_left.bind (run row12806Orientation.signs 11 0x21a77296975392539543324093b8b98553b4b9434031))).map Grid.toRows)
private def box12806_9_gram7_run0 : Option (Grid 12) := box12806_9_gram7_run0Rows.map Grid.ofRows
private theorem box12806_9_gram7_run0_eq : (box12806_9_gram6_left.bind (run row12806Orientation.signs 11 0x21a77296975392539543324093b8b98553b4b9434031)) = box12806_9_gram7_run0 := by decide +kernel

private theorem box12806_9_gram7_run : box12806_9_gram6_left.bind (run row12806Orientation.signs 11 0x21a77296975392539543324093b8b98553b4b9434031) = box12806_9_gram7_run0 :=
  box12806_9_gram7_run0_eq

def box12806_9_gram7 : Tree 12 := .close 11 0x21a77296975392539543324093b8b98553b4b9434031
private theorem box12806_9_gram7_checked : box12806_9_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12806_9_gram7_run (by decide +kernel)

private def box12806_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram6_right.bind (run row12806Orientation.signs 19 0xb983b94393423241423121402130432092769785938553b487b39243b7a172a1324140312130))).map Grid.toRows)
private def box12806_9_gram8_run0 : Option (Grid 12) := box12806_9_gram8_run0Rows.map Grid.ofRows
private theorem box12806_9_gram8_run0_eq : (box12806_9_gram6_right.bind (run row12806Orientation.signs 19 0xb983b94393423241423121402130432092769785938553b487b39243b7a172a1324140312130)) = box12806_9_gram8_run0 := by decide +kernel

private theorem box12806_9_gram8_run : box12806_9_gram6_right.bind (run row12806Orientation.signs 19 0xb983b94393423241423121402130432092769785938553b487b39243b7a172a1324140312130) = box12806_9_gram8_run0 :=
  box12806_9_gram8_run0_eq

def box12806_9_gram8 : Tree 12 := .close 19 0xb983b94393423241423121402130432092769785938553b487b39243b7a172a1324140312130
private theorem box12806_9_gram8_checked : box12806_9_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram8_run (by decide +kernel)

def box12806_9_gram6 : Tree 12 := .split 48 0x85b7a1542154324075ba42b5938551b487b3b173b7a1b2a1213085b7a15451b487b3b173b7a1324042b5a15451b4b173b7a1a15475ba42ba51b4b173b7a1b2a153b4a154b183817353baa3b751b487b3b173b7a151bab183814393b884b3b783 3 4 (45842348950986) box12806_9_gram7 box12806_9_gram8
private theorem box12806_9_gram6_checked : box12806_9_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_9_gram6_run box12806_9_gram6_left_eq box12806_9_gram6_right_eq box12806_9_gram7_checked box12806_9_gram8_checked

def box12806_9_gram4 : Tree 12 := .split 1 0x4031 3 11 (-184461637789601) box12806_9_gram5 box12806_9_gram6
private theorem box12806_9_gram4_checked : box12806_9_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram4_run box12806_9_gram4_left_eq box12806_9_gram4_right_eq box12806_9_gram5_checked box12806_9_gram6_checked

private def box12806_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_9_gram9_run0 : Option (Grid 12) := box12806_9_gram9_run0Rows.map Grid.ofRows
private theorem box12806_9_gram9_run0_eq : (box12806_9_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_9_gram9_run0 := by decide +kernel

private theorem box12806_9_gram9_run : box12806_9_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_9_gram9_run0 :=
  box12806_9_gram9_run0_eq

def box12806_9_gram9 : Tree 12 := .close 2 0x43204031
private theorem box12806_9_gram9_checked : box12806_9_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram9_run (by decide +kernel)

def box12806_9_gram3 : Tree 12 := .split 0 0x0 3 4 (68367291040059) box12806_9_gram4 box12806_9_gram9
private theorem box12806_9_gram3_checked : box12806_9_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram3_run box12806_9_gram3_left_eq box12806_9_gram3_right_eq box12806_9_gram4_checked box12806_9_gram9_checked

private theorem box12806_9_gram10_run : box12806_9_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_9_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_9_gram2_right

private def box12806_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram2_right 0 0 3 4 (68367291040059) false).map Grid.toRows)
private def box12806_9_gram10_left : Option (Grid 12) := box12806_9_gram10_leftRows.map Grid.ofRows
private theorem box12806_9_gram10_left_eq : splitChild? row12806Orientation.signs box12806_9_gram2_right 0 0 3 4 (68367291040059) false = box12806_9_gram10_left := by decide +kernel

private def box12806_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram2_right 0 0 3 4 (68367291040059) true).map Grid.toRows)
private def box12806_9_gram10_right : Option (Grid 12) := box12806_9_gram10_rightRows.map Grid.ofRows
private theorem box12806_9_gram10_right_eq : splitChild? row12806Orientation.signs box12806_9_gram2_right 0 0 3 4 (68367291040059) true = box12806_9_gram10_right := by decide +kernel

private def box12806_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram10_left.bind (run row12806Orientation.signs 4 0x814353baa3b484b3))).map Grid.toRows)
private def box12806_9_gram11_run0 : Option (Grid 12) := box12806_9_gram11_run0Rows.map Grid.ofRows
private theorem box12806_9_gram11_run0_eq : (box12806_9_gram10_left.bind (run row12806Orientation.signs 4 0x814353baa3b484b3)) = box12806_9_gram11_run0 := by decide +kernel

private theorem box12806_9_gram11_run : box12806_9_gram10_left.bind (run row12806Orientation.signs 4 0x814353baa3b484b3) = box12806_9_gram11_run0 :=
  box12806_9_gram11_run0_eq

private def box12806_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram11_run0 0 0 3 11 (-138420428953119) false).map Grid.toRows)
private def box12806_9_gram11_left : Option (Grid 12) := box12806_9_gram11_leftRows.map Grid.ofRows
private theorem box12806_9_gram11_left_eq : splitChild? row12806Orientation.signs box12806_9_gram11_run0 0 0 3 11 (-138420428953119) false = box12806_9_gram11_left := by decide +kernel

private def box12806_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram11_run0 0 0 3 11 (-138420428953119) true).map Grid.toRows)
private def box12806_9_gram11_right : Option (Grid 12) := box12806_9_gram11_rightRows.map Grid.ofRows
private theorem box12806_9_gram11_right_eq : splitChild? row12806Orientation.signs box12806_9_gram11_run0 0 0 3 11 (-138420428953119) true = box12806_9_gram11_right := by decide +kernel

private def box12806_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram11_left.bind (run row12806Orientation.signs 32 0x21b4321085b742b521b4a154b18381734253b24321303210215487b34253b7a12130321051b42154b183817351b487b3b18385438143b7a151ba53b484b3b183))).map Grid.toRows)
private def box12806_9_gram12_run0 : Option (Grid 12) := box12806_9_gram12_run0Rows.map Grid.ofRows
private theorem box12806_9_gram12_run0_eq : (box12806_9_gram11_left.bind (run row12806Orientation.signs 32 0x21b4321085b742b521b4a154b18381734253b24321303210215487b34253b7a12130321051b42154b183817351b487b3b18385438143b7a151ba53b484b3b183)) = box12806_9_gram12_run0 := by decide +kernel

private theorem box12806_9_gram12_run : box12806_9_gram11_left.bind (run row12806Orientation.signs 32 0x21b4321085b742b521b4a154b18381734253b24321303210215487b34253b7a12130321051b42154b183817351b487b3b18385438143b7a151ba53b484b3b183) = box12806_9_gram12_run0 :=
  box12806_9_gram12_run0_eq

private def box12806_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram12_run0 0 0 3 4 (45842348950986) false).map Grid.toRows)
private def box12806_9_gram12_left : Option (Grid 12) := box12806_9_gram12_leftRows.map Grid.ofRows
private theorem box12806_9_gram12_left_eq : splitChild? row12806Orientation.signs box12806_9_gram12_run0 0 0 3 4 (45842348950986) false = box12806_9_gram12_left := by decide +kernel

private def box12806_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram12_run0 0 0 3 4 (45842348950986) true).map Grid.toRows)
private def box12806_9_gram12_right : Option (Grid 12) := box12806_9_gram12_rightRows.map Grid.ofRows
private theorem box12806_9_gram12_right_eq : splitChild? row12806Orientation.signs box12806_9_gram12_run0 0 0 3 4 (45842348950986) true = box12806_9_gram12_right := by decide +kernel

private def box12806_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram12_left.bind (run row12806Orientation.signs 20 0x927697539543924393b8b94372a1213093b84253b9433240938553b421b4938484b3845342534031))).map Grid.toRows)
private def box12806_9_gram13_run0 : Option (Grid 12) := box12806_9_gram13_run0Rows.map Grid.ofRows
private theorem box12806_9_gram13_run0_eq : (box12806_9_gram12_left.bind (run row12806Orientation.signs 20 0x927697539543924393b8b94372a1213093b84253b9433240938553b421b4938484b3845342534031)) = box12806_9_gram13_run0 := by decide +kernel

private theorem box12806_9_gram13_run : box12806_9_gram12_left.bind (run row12806Orientation.signs 20 0x927697539543924393b8b94372a1213093b84253b9433240938553b421b4938484b3845342534031) = box12806_9_gram13_run0 :=
  box12806_9_gram13_run0_eq

def box12806_9_gram13 : Tree 12 := .close 20 0x927697539543924393b8b94372a1213093b84253b9433240938553b421b4938484b3845342534031
private theorem box12806_9_gram13_checked : box12806_9_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12806_9_gram13_run (by decide +kernel)

private def box12806_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram12_right.bind (run row12806Orientation.signs 18 0xa073a342a042704272a13241723142314031743021304320321021433241a04140312130))).map Grid.toRows)
private def box12806_9_gram14_run0 : Option (Grid 12) := box12806_9_gram14_run0Rows.map Grid.ofRows
private theorem box12806_9_gram14_run0_eq : (box12806_9_gram12_right.bind (run row12806Orientation.signs 18 0xa073a342a042704272a13241723142314031743021304320321021433241a04140312130)) = box12806_9_gram14_run0 := by decide +kernel

private theorem box12806_9_gram14_run : box12806_9_gram12_right.bind (run row12806Orientation.signs 18 0xa073a342a042704272a13241723142314031743021304320321021433241a04140312130) = box12806_9_gram14_run0 :=
  box12806_9_gram14_run0_eq

def box12806_9_gram14 : Tree 12 := .close 18 0xa073a342a042704272a13241723142314031743021304320321021433241a04140312130
private theorem box12806_9_gram14_checked : box12806_9_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram14_run (by decide +kernel)

def box12806_9_gram12 : Tree 12 := .split 32 0x21b4321085b742b521b4a154b18381734253b24321303210215487b34253b7a12130321051b42154b183817351b487b3b18385438143b7a151ba53b484b3b183 3 4 (45842348950986) box12806_9_gram13 box12806_9_gram14
private theorem box12806_9_gram12_checked : box12806_9_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram12_run box12806_9_gram12_left_eq box12806_9_gram12_right_eq box12806_9_gram13_checked box12806_9_gram14_checked

private def box12806_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram11_right.bind (run row12806Orientation.signs 32 0x312032b421b4b1834253b24343212130321032b421b481b3b18381734253b2432130321042b5215487b3b7a1b2a142ba51b4b1838143b2a151ba53b484b3b183))).map Grid.toRows)
private def box12806_9_gram15_run0 : Option (Grid 12) := box12806_9_gram15_run0Rows.map Grid.ofRows
private theorem box12806_9_gram15_run0_eq : (box12806_9_gram11_right.bind (run row12806Orientation.signs 32 0x312032b421b4b1834253b24343212130321032b421b481b3b18381734253b2432130321042b5215487b3b7a1b2a142ba51b4b1838143b2a151ba53b484b3b183)) = box12806_9_gram15_run0 := by decide +kernel

private theorem box12806_9_gram15_run : box12806_9_gram11_right.bind (run row12806Orientation.signs 32 0x312032b421b4b1834253b24343212130321032b421b481b3b18381734253b2432130321042b5215487b3b7a1b2a142ba51b4b1838143b2a151ba53b484b3b183) = box12806_9_gram15_run0 :=
  box12806_9_gram15_run0_eq

def box12806_9_gram15 : Tree 12 := .close 32 0x312032b421b4b1834253b24343212130321032b421b481b3b18381734253b2432130321042b5215487b3b7a1b2a142ba51b4b1838143b2a151ba53b484b3b183
private theorem box12806_9_gram15_checked : box12806_9_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram15_run (by decide +kernel)

def box12806_9_gram11 : Tree 12 := .split 4 0x814353baa3b484b3 3 11 (-138420428953119) box12806_9_gram12 box12806_9_gram15
private theorem box12806_9_gram11_checked : box12806_9_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram11_run box12806_9_gram11_left_eq box12806_9_gram11_right_eq box12806_9_gram12_checked box12806_9_gram15_checked

private def box12806_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram10_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_9_gram16_run0 : Option (Grid 12) := box12806_9_gram16_run0Rows.map Grid.ofRows
private theorem box12806_9_gram16_run0_eq : (box12806_9_gram10_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_9_gram16_run0 := by decide +kernel

private theorem box12806_9_gram16_run : box12806_9_gram10_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_9_gram16_run0 :=
  box12806_9_gram16_run0_eq

def box12806_9_gram16 : Tree 12 := .close 2 0x43204031
private theorem box12806_9_gram16_checked : box12806_9_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram16_run (by decide +kernel)

def box12806_9_gram10 : Tree 12 := .split 0 0x0 3 4 (68367291040059) box12806_9_gram11 box12806_9_gram16
private theorem box12806_9_gram10_checked : box12806_9_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_9_gram10_run box12806_9_gram10_left_eq box12806_9_gram10_right_eq box12806_9_gram11_checked box12806_9_gram16_checked

def box12806_9_gram2 : Tree 12 := .split 0 0x0 3 11 (-161441033371360) box12806_9_gram3 box12806_9_gram10
private theorem box12806_9_gram2_checked : box12806_9_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram2_run box12806_9_gram2_left_eq box12806_9_gram2_right_eq box12806_9_gram3_checked box12806_9_gram10_checked

private def box12806_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_9_gram17_run0 : Option (Grid 12) := box12806_9_gram17_run0Rows.map Grid.ofRows
private theorem box12806_9_gram17_run0_eq : (box12806_9_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_9_gram17_run0 := by decide +kernel

private theorem box12806_9_gram17_run : box12806_9_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_9_gram17_run0 :=
  box12806_9_gram17_run0_eq

def box12806_9_gram17 : Tree 12 := .close 1 0x3041
private theorem box12806_9_gram17_checked : box12806_9_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram17_run (by decide +kernel)

def box12806_9_gram1 : Tree 12 := .split 0 0x0 3 4 (113417175218204) box12806_9_gram2 box12806_9_gram17
private theorem box12806_9_gram1_checked : box12806_9_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram1_run box12806_9_gram1_left_eq box12806_9_gram1_right_eq box12806_9_gram2_checked box12806_9_gram17_checked

private def box12806_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram0_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_9_gram18_run0 : Option (Grid 12) := box12806_9_gram18_run0Rows.map Grid.ofRows
private theorem box12806_9_gram18_run0_eq : (box12806_9_gram0_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_9_gram18_run0 := by decide +kernel

private theorem box12806_9_gram18_run : box12806_9_gram0_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_9_gram18_run0 :=
  box12806_9_gram18_run0_eq

private def box12806_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram18_run0 0 0 3 4 (108730427570368) false).map Grid.toRows)
private def box12806_9_gram18_left : Option (Grid 12) := box12806_9_gram18_leftRows.map Grid.ofRows
private theorem box12806_9_gram18_left_eq : splitChild? row12806Orientation.signs box12806_9_gram18_run0 0 0 3 4 (108730427570368) false = box12806_9_gram18_left := by decide +kernel

private def box12806_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram18_run0 0 0 3 4 (108730427570368) true).map Grid.toRows)
private def box12806_9_gram18_right : Option (Grid 12) := box12806_9_gram18_rightRows.map Grid.ofRows
private theorem box12806_9_gram18_right_eq : splitChild? row12806Orientation.signs box12806_9_gram18_run0 0 0 3 4 (108730427570368) true = box12806_9_gram18_right := by decide +kernel

private theorem box12806_9_gram19_run : box12806_9_gram18_left.bind (run row12806Orientation.signs 0 0x0) = box12806_9_gram18_left :=
  run_from_zero row12806Orientation.signs 0 box12806_9_gram18_left

private def box12806_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram18_left 0 0 3 11 (-69358615698396) false).map Grid.toRows)
private def box12806_9_gram19_left : Option (Grid 12) := box12806_9_gram19_leftRows.map Grid.ofRows
private theorem box12806_9_gram19_left_eq : splitChild? row12806Orientation.signs box12806_9_gram18_left 0 0 3 11 (-69358615698396) false = box12806_9_gram19_left := by decide +kernel

private def box12806_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram18_left 0 0 3 11 (-69358615698396) true).map Grid.toRows)
private def box12806_9_gram19_right : Option (Grid 12) := box12806_9_gram19_rightRows.map Grid.ofRows
private theorem box12806_9_gram19_right_eq : splitChild? row12806Orientation.signs box12806_9_gram18_left 0 0 3 11 (-69358615698396) true = box12806_9_gram19_right := by decide +kernel

private def box12806_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_9_gram20_run0 : Option (Grid 12) := box12806_9_gram20_run0Rows.map Grid.ofRows
private theorem box12806_9_gram20_run0_eq : (box12806_9_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_9_gram20_run0 := by decide +kernel

private theorem box12806_9_gram20_run : box12806_9_gram19_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_9_gram20_run0 :=
  box12806_9_gram20_run0_eq

private def box12806_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram20_run0 0 0 3 4 (66023917216141) false).map Grid.toRows)
private def box12806_9_gram20_left : Option (Grid 12) := box12806_9_gram20_leftRows.map Grid.ofRows
private theorem box12806_9_gram20_left_eq : splitChild? row12806Orientation.signs box12806_9_gram20_run0 0 0 3 4 (66023917216141) false = box12806_9_gram20_left := by decide +kernel

private def box12806_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram20_run0 0 0 3 4 (66023917216141) true).map Grid.toRows)
private def box12806_9_gram20_right : Option (Grid 12) := box12806_9_gram20_rightRows.map Grid.ofRows
private theorem box12806_9_gram20_right_eq : splitChild? row12806Orientation.signs box12806_9_gram20_run0 0 0 3 4 (66023917216141) true = box12806_9_gram20_right := by decide +kernel

private def box12806_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram20_left.bind (run row12806Orientation.signs 3 0x8143a0414031))).map Grid.toRows)
private def box12806_9_gram21_run0 : Option (Grid 12) := box12806_9_gram21_run0Rows.map Grid.ofRows
private theorem box12806_9_gram21_run0_eq : (box12806_9_gram20_left.bind (run row12806Orientation.signs 3 0x8143a0414031)) = box12806_9_gram21_run0 := by decide +kernel

private theorem box12806_9_gram21_run : box12806_9_gram20_left.bind (run row12806Orientation.signs 3 0x8143a0414031) = box12806_9_gram21_run0 :=
  box12806_9_gram21_run0_eq

private def box12806_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram21_run0 0 0 3 11 (-92379220116637) false).map Grid.toRows)
private def box12806_9_gram21_left : Option (Grid 12) := box12806_9_gram21_leftRows.map Grid.ofRows
private theorem box12806_9_gram21_left_eq : splitChild? row12806Orientation.signs box12806_9_gram21_run0 0 0 3 11 (-92379220116637) false = box12806_9_gram21_left := by decide +kernel

private def box12806_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram21_run0 0 0 3 11 (-92379220116637) true).map Grid.toRows)
private def box12806_9_gram21_right : Option (Grid 12) := box12806_9_gram21_rightRows.map Grid.ofRows
private theorem box12806_9_gram21_right_eq : splitChild? row12806Orientation.signs box12806_9_gram21_run0 0 0 3 11 (-92379220116637) true = box12806_9_gram21_right := by decide +kernel

private def box12806_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b442533210215451b4b183814351ba53b484b3b183))).map Grid.toRows)
private def box12806_9_gram22_run0 : Option (Grid 12) := box12806_9_gram22_run0Rows.map Grid.ofRows
private theorem box12806_9_gram22_run0_eq : (box12806_9_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b442533210215451b4b183814351ba53b484b3b183)) = box12806_9_gram22_run0 := by decide +kernel

private theorem box12806_9_gram22_run : box12806_9_gram21_left.bind (run row12806Orientation.signs 13 0x312032b421b442533210215451b4b183814351ba53b484b3b183) = box12806_9_gram22_run0 :=
  box12806_9_gram22_run0_eq

def box12806_9_gram22 : Tree 12 := .close 13 0x312032b421b442533210215451b4b183814351ba53b484b3b183
private theorem box12806_9_gram22_checked : box12806_9_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box12806_9_gram22_run (by decide +kernel)

private def box12806_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram21_right.bind (run row12806Orientation.signs 15 0x42b3b243324042b540b1b2a121a042baa0b4b1838143b043b2a184b3b183))).map Grid.toRows)
private def box12806_9_gram23_run0 : Option (Grid 12) := box12806_9_gram23_run0Rows.map Grid.ofRows
private theorem box12806_9_gram23_run0_eq : (box12806_9_gram21_right.bind (run row12806Orientation.signs 15 0x42b3b243324042b540b1b2a121a042baa0b4b1838143b043b2a184b3b183)) = box12806_9_gram23_run0 := by decide +kernel

private theorem box12806_9_gram23_run : box12806_9_gram21_right.bind (run row12806Orientation.signs 15 0x42b3b243324042b540b1b2a121a042baa0b4b1838143b043b2a184b3b183) = box12806_9_gram23_run0 :=
  box12806_9_gram23_run0_eq

def box12806_9_gram23 : Tree 12 := .close 15 0x42b3b243324042b540b1b2a121a042baa0b4b1838143b043b2a184b3b183
private theorem box12806_9_gram23_checked : box12806_9_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram23_run (by decide +kernel)

def box12806_9_gram21 : Tree 12 := .split 3 0x8143a0414031 3 11 (-92379220116637) box12806_9_gram22 box12806_9_gram23
private theorem box12806_9_gram21_checked : box12806_9_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram21_run box12806_9_gram21_left_eq box12806_9_gram21_right_eq box12806_9_gram22_checked box12806_9_gram23_checked

private def box12806_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram20_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_9_gram24_run0 : Option (Grid 12) := box12806_9_gram24_run0Rows.map Grid.ofRows
private theorem box12806_9_gram24_run0_eq : (box12806_9_gram20_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_9_gram24_run0 := by decide +kernel

private theorem box12806_9_gram24_run : box12806_9_gram20_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_9_gram24_run0 :=
  box12806_9_gram24_run0_eq

def box12806_9_gram24 : Tree 12 := .close 2 0x43204031
private theorem box12806_9_gram24_checked : box12806_9_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram24_run (by decide +kernel)

def box12806_9_gram20 : Tree 12 := .split 2 0x53baa3b4 3 4 (66023917216141) box12806_9_gram21 box12806_9_gram24
private theorem box12806_9_gram20_checked : box12806_9_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram20_run box12806_9_gram20_left_eq box12806_9_gram20_right_eq box12806_9_gram21_checked box12806_9_gram24_checked

private def box12806_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram19_right.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_9_gram25_run0 : Option (Grid 12) := box12806_9_gram25_run0Rows.map Grid.ofRows
private theorem box12806_9_gram25_run0_eq : (box12806_9_gram19_right.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_9_gram25_run0 := by decide +kernel

private theorem box12806_9_gram25_run : box12806_9_gram19_right.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_9_gram25_run0 :=
  box12806_9_gram25_run0_eq

private def box12806_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram25_run0 0 0 3 4 (66023917216141) false).map Grid.toRows)
private def box12806_9_gram25_left : Option (Grid 12) := box12806_9_gram25_leftRows.map Grid.ofRows
private theorem box12806_9_gram25_left_eq : splitChild? row12806Orientation.signs box12806_9_gram25_run0 0 0 3 4 (66023917216141) false = box12806_9_gram25_left := by decide +kernel

private def box12806_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_9_gram25_run0 0 0 3 4 (66023917216141) true).map Grid.toRows)
private def box12806_9_gram25_right : Option (Grid 12) := box12806_9_gram25_rightRows.map Grid.ofRows
private theorem box12806_9_gram25_right_eq : splitChild? row12806Orientation.signs box12806_9_gram25_run0 0 0 3 4 (66023917216141) true = box12806_9_gram25_right := by decide +kernel

private def box12806_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram25_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031))).map Grid.toRows)
private def box12806_9_gram26_run0 : Option (Grid 12) := box12806_9_gram26_run0Rows.map Grid.ofRows
private theorem box12806_9_gram26_run0_eq : (box12806_9_gram25_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031)) = box12806_9_gram26_run0 := by decide +kernel

private theorem box12806_9_gram26_run : box12806_9_gram25_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031) = box12806_9_gram26_run0 :=
  box12806_9_gram26_run0_eq

def box12806_9_gram26 : Tree 12 := .close 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031
private theorem box12806_9_gram26_checked : box12806_9_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box12806_9_gram26_run (by decide +kernel)

private def box12806_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram25_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_9_gram27_run0 : Option (Grid 12) := box12806_9_gram27_run0Rows.map Grid.ofRows
private theorem box12806_9_gram27_run0_eq : (box12806_9_gram25_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_9_gram27_run0 := by decide +kernel

private theorem box12806_9_gram27_run : box12806_9_gram25_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_9_gram27_run0 :=
  box12806_9_gram27_run0_eq

def box12806_9_gram27 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_9_gram27_checked : box12806_9_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram27_run (by decide +kernel)

def box12806_9_gram25 : Tree 12 := .split 2 0x53baa3b4 3 4 (66023917216141) box12806_9_gram26 box12806_9_gram27
private theorem box12806_9_gram25_checked : box12806_9_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box12806_9_gram25_run box12806_9_gram25_left_eq box12806_9_gram25_right_eq box12806_9_gram26_checked box12806_9_gram27_checked

def box12806_9_gram19 : Tree 12 := .split 0 0x0 3 11 (-69358615698396) box12806_9_gram20 box12806_9_gram25
private theorem box12806_9_gram19_checked : box12806_9_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box12806_9_gram19_run box12806_9_gram19_left_eq box12806_9_gram19_right_eq box12806_9_gram20_checked box12806_9_gram25_checked

private def box12806_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_9_gram18_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_9_gram28_run0 : Option (Grid 12) := box12806_9_gram28_run0Rows.map Grid.ofRows
private theorem box12806_9_gram28_run0_eq : (box12806_9_gram18_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_9_gram28_run0 := by decide +kernel

private theorem box12806_9_gram28_run : box12806_9_gram18_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_9_gram28_run0 :=
  box12806_9_gram28_run0_eq

def box12806_9_gram28 : Tree 12 := .close 1 0x3041
private theorem box12806_9_gram28_checked : box12806_9_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12806_9_gram28_run (by decide +kernel)

def box12806_9_gram18 : Tree 12 := .split 1 0xb083 3 4 (108730427570368) box12806_9_gram19 box12806_9_gram28
private theorem box12806_9_gram18_checked : box12806_9_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_9_gram18_run box12806_9_gram18_left_eq box12806_9_gram18_right_eq box12806_9_gram19_checked box12806_9_gram28_checked

def box12806_9_gram0 : Tree 12 := .split 6 0x321021303210b1a421303210 3 11 (-115399824534878) box12806_9_gram1 box12806_9_gram18
private theorem box12806_9_gram0_checked : box12806_9_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_9_start = true :=
  Tree.checkToFrom_split_eq box12806_9_gram0_run box12806_9_gram0_left_eq box12806_9_gram0_right_eq box12806_9_gram1_checked box12806_9_gram18_checked

def box12806_9 : CoherenceTree 12 := .box box12806_9_gram0

theorem box12806_9_checked : box12806_9.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12806_9_gram0)
    box12806_9_start_eq box12806_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

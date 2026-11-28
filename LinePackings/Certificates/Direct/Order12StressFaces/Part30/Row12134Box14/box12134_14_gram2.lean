module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram1_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_14_gram2_run0 : Option (Grid 12) := box12134_14_gram2_run0Rows.map Grid.ofRows
private theorem box12134_14_gram2_run0_eq : (box12134_14_gram1_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_14_gram2_run0 := by decide +kernel

private theorem box12134_14_gram2_run : box12134_14_gram1_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_14_gram2_run0 :=
  box12134_14_gram2_run0_eq

private def box12134_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram2_run0 0 0 9 10 (119053892000608) false).map Grid.toRows)
private def box12134_14_gram2_left : Option (Grid 12) := box12134_14_gram2_leftRows.map Grid.ofRows
private theorem box12134_14_gram2_left_eq : splitChild? row12134Orientation.signs box12134_14_gram2_run0 0 0 9 10 (119053892000608) false = box12134_14_gram2_left := by decide +kernel

private def box12134_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram2_run0 0 0 9 10 (119053892000608) true).map Grid.toRows)
private def box12134_14_gram2_right : Option (Grid 12) := box12134_14_gram2_rightRows.map Grid.ofRows
private theorem box12134_14_gram2_right_eq : splitChild? row12134Orientation.signs box12134_14_gram2_run0 0 0 9 10 (119053892000608) true = box12134_14_gram2_right := by decide +kernel

private def box12134_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram2_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_14_gram3_run0 : Option (Grid 12) := box12134_14_gram3_run0Rows.map Grid.ofRows
private theorem box12134_14_gram3_run0_eq : (box12134_14_gram2_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_14_gram3_run0 := by decide +kernel

private theorem box12134_14_gram3_run : box12134_14_gram2_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_14_gram3_run0 :=
  box12134_14_gram3_run0_eq

private def box12134_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_run0 0 0 3 9 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram3_left : Option (Grid 12) := box12134_14_gram3_leftRows.map Grid.ofRows
private theorem box12134_14_gram3_left_eq : splitChild? row12134Orientation.signs box12134_14_gram3_run0 0 0 3 9 (73916127129659) false = box12134_14_gram3_left := by decide +kernel

private def box12134_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_run0 0 0 3 9 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram3_right : Option (Grid 12) := box12134_14_gram3_rightRows.map Grid.ofRows
private theorem box12134_14_gram3_right_eq : splitChild? row12134Orientation.signs box12134_14_gram3_run0 0 0 3 9 (73916127129659) true = box12134_14_gram3_right := by decide +kernel

private theorem box12134_14_gram4_run : box12134_14_gram3_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram3_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram3_left

private def box12134_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_left 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12134_14_gram4_left : Option (Grid 12) := box12134_14_gram4_leftRows.map Grid.ofRows
private theorem box12134_14_gram4_left_eq : splitChild? row12134Orientation.signs box12134_14_gram3_left 0 0 3 10 (-164191656871557) false = box12134_14_gram4_left := by decide +kernel

private def box12134_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_left 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12134_14_gram4_right : Option (Grid 12) := box12134_14_gram4_rightRows.map Grid.ofRows
private theorem box12134_14_gram4_right_eq : splitChild? row12134Orientation.signs box12134_14_gram3_left 0 0 3 10 (-164191656871557) true = box12134_14_gram4_right := by decide +kernel

private def box12134_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram4_left.bind (run row12134Orientation.signs 15 0x43b9b3a7b794a3949783a94343a1b4a993a487a3a893a873a173a94343a1))).map Grid.toRows)
private def box12134_14_gram5_run0 : Option (Grid 12) := box12134_14_gram5_run0Rows.map Grid.ofRows
private theorem box12134_14_gram5_run0_eq : (box12134_14_gram4_left.bind (run row12134Orientation.signs 15 0x43b9b3a7b794a3949783a94343a1b4a993a487a3a893a873a173a94343a1)) = box12134_14_gram5_run0 := by decide +kernel

private theorem box12134_14_gram5_run : box12134_14_gram4_left.bind (run row12134Orientation.signs 15 0x43b9b3a7b794a3949783a94343a1b4a993a487a3a893a873a173a94343a1) = box12134_14_gram5_run0 :=
  box12134_14_gram5_run0_eq

def box12134_14_gram5 : Tree 12 := .close 15 0x43b9b3a7b794a3949783a94343a1b4a993a487a3a893a873a173a94343a1
private theorem box12134_14_gram5_checked : box12134_14_gram5.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram5_run (by decide +kernel)

private def box12134_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893))).map Grid.toRows)
private def box12134_14_gram6_run0 : Option (Grid 12) := box12134_14_gram6_run0Rows.map Grid.ofRows
private theorem box12134_14_gram6_run0_eq : (box12134_14_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893)) = box12134_14_gram6_run0 := by decide +kernel

private theorem box12134_14_gram6_run : box12134_14_gram4_right.bind (run row12134Orientation.signs 3 0x978387a3a893) = box12134_14_gram6_run0 :=
  box12134_14_gram6_run0_eq

private def box12134_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram6_run0 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram6_left : Option (Grid 12) := box12134_14_gram6_leftRows.map Grid.ofRows
private theorem box12134_14_gram6_left_eq : splitChild? row12134Orientation.signs box12134_14_gram6_run0 0 0 9 10 (73916127129659) false = box12134_14_gram6_left := by decide +kernel

private def box12134_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram6_run0 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram6_right : Option (Grid 12) := box12134_14_gram6_rightRows.map Grid.ofRows
private theorem box12134_14_gram6_right_eq : splitChild? row12134Orientation.signs box12134_14_gram6_run0 0 0 9 10 (73916127129659) true = box12134_14_gram6_right := by decide +kernel

private def box12134_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4))).map Grid.toRows)
private def box12134_14_gram7_run0 : Option (Grid 12) := box12134_14_gram7_run0Rows.map Grid.ofRows
private theorem box12134_14_gram7_run0_eq : (box12134_14_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4)) = box12134_14_gram7_run0 := by decide +kernel

private theorem box12134_14_gram7_run : box12134_14_gram6_left.bind (run row12134Orientation.signs 2 0xa39797a4) = box12134_14_gram7_run0 :=
  box12134_14_gram7_run0_eq

def box12134_14_gram7 : Tree 12 := .close 2 0xa39797a4
private theorem box12134_14_gram7_checked : box12134_14_gram7.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram7_run (by decide +kernel)

private def box12134_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram6_right.bind (run row12134Orientation.signs 18 0xa9b3a94393ba43b9b3a7b794b394a394b49343b9b3a7b794b3949783b4a943a987a3a893))).map Grid.toRows)
private def box12134_14_gram8_run0 : Option (Grid 12) := box12134_14_gram8_run0Rows.map Grid.ofRows
private theorem box12134_14_gram8_run0_eq : (box12134_14_gram6_right.bind (run row12134Orientation.signs 18 0xa9b3a94393ba43b9b3a7b794b394a394b49343b9b3a7b794b3949783b4a943a987a3a893)) = box12134_14_gram8_run0 := by decide +kernel

private theorem box12134_14_gram8_run : box12134_14_gram6_right.bind (run row12134Orientation.signs 18 0xa9b3a94393ba43b9b3a7b794b394a394b49343b9b3a7b794b3949783b4a943a987a3a893) = box12134_14_gram8_run0 :=
  box12134_14_gram8_run0_eq

def box12134_14_gram8 : Tree 12 := .close 18 0xa9b3a94393ba43b9b3a7b794b394a394b49343b9b3a7b794b3949783b4a943a987a3a893
private theorem box12134_14_gram8_checked : box12134_14_gram8.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram8_run (by decide +kernel)

def box12134_14_gram6 : Tree 12 := .split 3 0x978387a3a893 9 10 (73916127129659) box12134_14_gram7 box12134_14_gram8
private theorem box12134_14_gram6_checked : box12134_14_gram6.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram6_run box12134_14_gram6_left_eq box12134_14_gram6_right_eq box12134_14_gram7_checked box12134_14_gram8_checked

def box12134_14_gram4 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12134_14_gram5 box12134_14_gram6
private theorem box12134_14_gram4_checked : box12134_14_gram4.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram4_run box12134_14_gram4_left_eq box12134_14_gram4_right_eq box12134_14_gram5_checked box12134_14_gram6_checked

private theorem box12134_14_gram9_run : box12134_14_gram3_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram3_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram3_right

private def box12134_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_right 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12134_14_gram9_left : Option (Grid 12) := box12134_14_gram9_leftRows.map Grid.ofRows
private theorem box12134_14_gram9_left_eq : splitChild? row12134Orientation.signs box12134_14_gram3_right 0 0 3 10 (-164191656871557) false = box12134_14_gram9_left := by decide +kernel

private def box12134_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram3_right 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12134_14_gram9_right : Option (Grid 12) := box12134_14_gram9_rightRows.map Grid.ofRows
private theorem box12134_14_gram9_right_eq : splitChild? row12134Orientation.signs box12134_14_gram3_right 0 0 3 10 (-164191656871557) true = box12134_14_gram9_right := by decide +kernel

private def box12134_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b1949174a1739743719497838743914343a1b4a987a38493a873a17343a1))).map Grid.toRows)
private def box12134_14_gram10_run0 : Option (Grid 12) := box12134_14_gram10_run0Rows.map Grid.ofRows
private theorem box12134_14_gram10_run0_eq : (box12134_14_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b1949174a1739743719497838743914343a1b4a987a38493a873a17343a1)) = box12134_14_gram10_run0 := by decide +kernel

private theorem box12134_14_gram10_run : box12134_14_gram9_left.bind (run row12134Orientation.signs 17 0xb1a7b794b1949174a1739743719497838743914343a1b4a987a38493a873a17343a1) = box12134_14_gram10_run0 :=
  box12134_14_gram10_run0_eq

def box12134_14_gram10 : Tree 12 := .close 17 0xb1a7b794b1949174a1739743719497838743914343a1b4a987a38493a873a17343a1
private theorem box12134_14_gram10_checked : box12134_14_gram10.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram10_run (by decide +kernel)

private theorem box12134_14_gram11_run : box12134_14_gram9_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram9_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram9_right

private def box12134_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram9_right 0 0 9 10 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram11_left : Option (Grid 12) := box12134_14_gram11_leftRows.map Grid.ofRows
private theorem box12134_14_gram11_left_eq : splitChild? row12134Orientation.signs box12134_14_gram9_right 0 0 9 10 (73916127129659) false = box12134_14_gram11_left := by decide +kernel

private def box12134_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram9_right 0 0 9 10 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram11_right : Option (Grid 12) := box12134_14_gram11_rightRows.map Grid.ofRows
private theorem box12134_14_gram11_right_eq : splitChild? row12134Orientation.signs box12134_14_gram9_right 0 0 9 10 (73916127129659) true = box12134_14_gram11_right := by decide +kernel

private def box12134_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram11_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_14_gram12_run0 : Option (Grid 12) := box12134_14_gram12_run0Rows.map Grid.ofRows
private theorem box12134_14_gram12_run0_eq : (box12134_14_gram11_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_14_gram12_run0 := by decide +kernel

private theorem box12134_14_gram12_run : box12134_14_gram11_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_14_gram12_run0 :=
  box12134_14_gram12_run0_eq

def box12134_14_gram12 : Tree 12 := .close 9 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_14_gram12_checked : box12134_14_gram12.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram12_run (by decide +kernel)

private def box12134_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_14_gram13_run0 : Option (Grid 12) := box12134_14_gram13_run0Rows.map Grid.ofRows
private theorem box12134_14_gram13_run0_eq : (box12134_14_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram13_run0 := by decide +kernel

private theorem box12134_14_gram13_run : box12134_14_gram11_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram13_run0 :=
  box12134_14_gram13_run0_eq

private def box12134_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram13_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram13_left : Option (Grid 12) := box12134_14_gram13_leftRows.map Grid.ofRows
private theorem box12134_14_gram13_left_eq : splitChild? row12134Orientation.signs box12134_14_gram13_run0 0 0 3 9 (96485009565133) false = box12134_14_gram13_left := by decide +kernel

private def box12134_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram13_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram13_right : Option (Grid 12) := box12134_14_gram13_rightRows.map Grid.ofRows
private theorem box12134_14_gram13_right_eq : splitChild? row12134Orientation.signs box12134_14_gram13_run0 0 0 3 9 (96485009565133) true = box12134_14_gram13_right := by decide +kernel

private def box12134_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram13_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893))).map Grid.toRows)
private def box12134_14_gram14_run0 : Option (Grid 12) := box12134_14_gram14_run0Rows.map Grid.ofRows
private theorem box12134_14_gram14_run0_eq : (box12134_14_gram13_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893)) = box12134_14_gram14_run0 := by decide +kernel

private theorem box12134_14_gram14_run : box12134_14_gram13_left.bind (run row12134Orientation.signs 4 0xb794978387a3a893) = box12134_14_gram14_run0 :=
  box12134_14_gram14_run0_eq

private def box12134_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram14_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box12134_14_gram14_left : Option (Grid 12) := box12134_14_gram14_leftRows.map Grid.ofRows
private theorem box12134_14_gram14_left_eq : splitChild? row12134Orientation.signs box12134_14_gram14_run0 0 0 3 10 (-141622774436083) false = box12134_14_gram14_left := by decide +kernel

private def box12134_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram14_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box12134_14_gram14_right : Option (Grid 12) := box12134_14_gram14_rightRows.map Grid.ofRows
private theorem box12134_14_gram14_right_eq : splitChild? row12134Orientation.signs box12134_14_gram14_run0 0 0 3 10 (-141622774436083) true = box12134_14_gram14_right := by decide +kernel

private def box12134_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram14_left.bind (run row12134Orientation.signs 3 0xa04343b9b3a7))).map Grid.toRows)
private def box12134_14_gram15_run0 : Option (Grid 12) := box12134_14_gram15_run0Rows.map Grid.ofRows
private theorem box12134_14_gram15_run0_eq : (box12134_14_gram14_left.bind (run row12134Orientation.signs 3 0xa04343b9b3a7)) = box12134_14_gram15_run0 := by decide +kernel

private theorem box12134_14_gram15_run : box12134_14_gram14_left.bind (run row12134Orientation.signs 3 0xa04343b9b3a7) = box12134_14_gram15_run0 :=
  box12134_14_gram15_run0_eq

def box12134_14_gram15 : Tree 12 := .close 3 0xa04343b9b3a7
private theorem box12134_14_gram15_checked : box12134_14_gram15.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram15_run (by decide +kernel)

private def box12134_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram14_right.bind (run row12134Orientation.signs 3 0xa04343b9b3a7))).map Grid.toRows)
private def box12134_14_gram16_run0 : Option (Grid 12) := box12134_14_gram16_run0Rows.map Grid.ofRows
private theorem box12134_14_gram16_run0_eq : (box12134_14_gram14_right.bind (run row12134Orientation.signs 3 0xa04343b9b3a7)) = box12134_14_gram16_run0 := by decide +kernel

private theorem box12134_14_gram16_run : box12134_14_gram14_right.bind (run row12134Orientation.signs 3 0xa04343b9b3a7) = box12134_14_gram16_run0 :=
  box12134_14_gram16_run0_eq

def box12134_14_gram16 : Tree 12 := .close 3 0xa04343b9b3a7
private theorem box12134_14_gram16_checked : box12134_14_gram16.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram16_run (by decide +kernel)

def box12134_14_gram14 : Tree 12 := .split 4 0xb794978387a3a893 3 10 (-141622774436083) box12134_14_gram15 box12134_14_gram16
private theorem box12134_14_gram14_checked : box12134_14_gram14.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram14_run box12134_14_gram14_left_eq box12134_14_gram14_right_eq box12134_14_gram15_checked box12134_14_gram16_checked

private def box12134_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram13_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_14_gram17_run0 : Option (Grid 12) := box12134_14_gram17_run0Rows.map Grid.ofRows
private theorem box12134_14_gram17_run0_eq : (box12134_14_gram13_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_14_gram17_run0 := by decide +kernel

private theorem box12134_14_gram17_run : box12134_14_gram13_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_14_gram17_run0 :=
  box12134_14_gram17_run0_eq

private def box12134_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram17_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box12134_14_gram17_left : Option (Grid 12) := box12134_14_gram17_leftRows.map Grid.ofRows
private theorem box12134_14_gram17_left_eq : splitChild? row12134Orientation.signs box12134_14_gram17_run0 0 0 3 10 (-141622774436083) false = box12134_14_gram17_left := by decide +kernel

private def box12134_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram17_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box12134_14_gram17_right : Option (Grid 12) := box12134_14_gram17_rightRows.map Grid.ofRows
private theorem box12134_14_gram17_right_eq : splitChild? row12134Orientation.signs box12134_14_gram17_run0 0 0 3 10 (-141622774436083) true = box12134_14_gram17_right := by decide +kernel

private def box12134_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram17_left.bind (run row12134Orientation.signs 13 0x974171949174918397bab794817484939783817343a787a3a893))).map Grid.toRows)
private def box12134_14_gram18_run0 : Option (Grid 12) := box12134_14_gram18_run0Rows.map Grid.ofRows
private theorem box12134_14_gram18_run0_eq : (box12134_14_gram17_left.bind (run row12134Orientation.signs 13 0x974171949174918397bab794817484939783817343a787a3a893)) = box12134_14_gram18_run0 := by decide +kernel

private theorem box12134_14_gram18_run : box12134_14_gram17_left.bind (run row12134Orientation.signs 13 0x974171949174918397bab794817484939783817343a787a3a893) = box12134_14_gram18_run0 :=
  box12134_14_gram18_run0_eq

def box12134_14_gram18 : Tree 12 := .close 13 0x974171949174918397bab794817484939783817343a787a3a893
private theorem box12134_14_gram18_checked : box12134_14_gram18.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram18_run (by decide +kernel)

private def box12134_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram17_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893))).map Grid.toRows)
private def box12134_14_gram19_run0 : Option (Grid 12) := box12134_14_gram19_run0Rows.map Grid.ofRows
private theorem box12134_14_gram19_run0_eq : (box12134_14_gram17_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893)) = box12134_14_gram19_run0 := by decide +kernel

private theorem box12134_14_gram19_run : box12134_14_gram17_right.bind (run row12134Orientation.signs 5 0xb3a7b794978387a3a893) = box12134_14_gram19_run0 :=
  box12134_14_gram19_run0_eq

private def box12134_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram19_run0 0 0 9 10 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram19_left : Option (Grid 12) := box12134_14_gram19_leftRows.map Grid.ofRows
private theorem box12134_14_gram19_left_eq : splitChild? row12134Orientation.signs box12134_14_gram19_run0 0 0 9 10 (96485009565133) false = box12134_14_gram19_left := by decide +kernel

private def box12134_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram19_run0 0 0 9 10 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram19_right : Option (Grid 12) := box12134_14_gram19_rightRows.map Grid.ofRows
private theorem box12134_14_gram19_right_eq : splitChild? row12134Orientation.signs box12134_14_gram19_run0 0 0 9 10 (96485009565133) true = box12134_14_gram19_right := by decide +kernel

private def box12134_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram19_left.bind (run row12134Orientation.signs 3 0xa39797a497a3))).map Grid.toRows)
private def box12134_14_gram20_run0 : Option (Grid 12) := box12134_14_gram20_run0Rows.map Grid.ofRows
private theorem box12134_14_gram20_run0_eq : (box12134_14_gram19_left.bind (run row12134Orientation.signs 3 0xa39797a497a3)) = box12134_14_gram20_run0 := by decide +kernel

private theorem box12134_14_gram20_run : box12134_14_gram19_left.bind (run row12134Orientation.signs 3 0xa39797a497a3) = box12134_14_gram20_run0 :=
  box12134_14_gram20_run0_eq

def box12134_14_gram20 : Tree 12 := .close 3 0xa39797a497a3
private theorem box12134_14_gram20_checked : box12134_14_gram20.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram20_run (by decide +kernel)

private def box12134_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram19_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9))).map Grid.toRows)
private def box12134_14_gram21_run0 : Option (Grid 12) := box12134_14_gram21_run0Rows.map Grid.ofRows
private theorem box12134_14_gram21_run0_eq : (box12134_14_gram19_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9)) = box12134_14_gram21_run0 := by decide +kernel

private theorem box12134_14_gram21_run : box12134_14_gram19_right.bind (run row12134Orientation.signs 3 0x304143b9b4a9) = box12134_14_gram21_run0 :=
  box12134_14_gram21_run0_eq

def box12134_14_gram21 : Tree 12 := .close 3 0x304143b9b4a9
private theorem box12134_14_gram21_checked : box12134_14_gram21.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram21_run (by decide +kernel)

def box12134_14_gram19 : Tree 12 := .split 5 0xb3a7b794978387a3a893 9 10 (96485009565133) box12134_14_gram20 box12134_14_gram21
private theorem box12134_14_gram19_checked : box12134_14_gram19.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram19_run box12134_14_gram19_left_eq box12134_14_gram19_right_eq box12134_14_gram20_checked box12134_14_gram21_checked

def box12134_14_gram17 : Tree 12 := .split 1 0x8193 3 10 (-141622774436083) box12134_14_gram18 box12134_14_gram19
private theorem box12134_14_gram17_checked : box12134_14_gram17.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram17_run box12134_14_gram17_left_eq box12134_14_gram17_right_eq box12134_14_gram18_checked box12134_14_gram19_checked

def box12134_14_gram13 : Tree 12 := .split 1 0xb4a9 3 9 (96485009565133) box12134_14_gram14 box12134_14_gram17
private theorem box12134_14_gram13_checked : box12134_14_gram13.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram13_run box12134_14_gram13_left_eq box12134_14_gram13_right_eq box12134_14_gram14_checked box12134_14_gram17_checked

def box12134_14_gram11 : Tree 12 := .split 0 0x0 9 10 (73916127129659) box12134_14_gram12 box12134_14_gram13
private theorem box12134_14_gram11_checked : box12134_14_gram11.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram11_run box12134_14_gram11_left_eq box12134_14_gram11_right_eq box12134_14_gram12_checked box12134_14_gram13_checked

def box12134_14_gram9 : Tree 12 := .split 0 0x0 3 10 (-164191656871557) box12134_14_gram10 box12134_14_gram11
private theorem box12134_14_gram9_checked : box12134_14_gram9.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram9_run box12134_14_gram9_left_eq box12134_14_gram9_right_eq box12134_14_gram10_checked box12134_14_gram11_checked

def box12134_14_gram3 : Tree 12 := .split 1 0x97a4 3 9 (73916127129659) box12134_14_gram4 box12134_14_gram9
private theorem box12134_14_gram3_checked : box12134_14_gram3.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram3_run box12134_14_gram3_left_eq box12134_14_gram3_right_eq box12134_14_gram4_checked box12134_14_gram9_checked

private def box12134_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram2_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_14_gram22_run0 : Option (Grid 12) := box12134_14_gram22_run0Rows.map Grid.ofRows
private theorem box12134_14_gram22_run0_eq : (box12134_14_gram2_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_14_gram22_run0 := by decide +kernel

private theorem box12134_14_gram22_run : box12134_14_gram2_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_14_gram22_run0 :=
  box12134_14_gram22_run0_eq

private def box12134_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram22_run0 0 0 3 9 (73916127129659) false).map Grid.toRows)
private def box12134_14_gram22_left : Option (Grid 12) := box12134_14_gram22_leftRows.map Grid.ofRows
private theorem box12134_14_gram22_left_eq : splitChild? row12134Orientation.signs box12134_14_gram22_run0 0 0 3 9 (73916127129659) false = box12134_14_gram22_left := by decide +kernel

private def box12134_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram22_run0 0 0 3 9 (73916127129659) true).map Grid.toRows)
private def box12134_14_gram22_right : Option (Grid 12) := box12134_14_gram22_rightRows.map Grid.ofRows
private theorem box12134_14_gram22_right_eq : splitChild? row12134Orientation.signs box12134_14_gram22_run0 0 0 3 9 (73916127129659) true = box12134_14_gram22_right := by decide +kernel

private theorem box12134_14_gram23_run : box12134_14_gram22_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram22_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram22_left

private def box12134_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram22_left 0 0 9 10 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram23_left : Option (Grid 12) := box12134_14_gram23_leftRows.map Grid.ofRows
private theorem box12134_14_gram23_left_eq : splitChild? row12134Orientation.signs box12134_14_gram22_left 0 0 9 10 (164191656871557) false = box12134_14_gram23_left := by decide +kernel

private def box12134_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram22_left 0 0 9 10 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram23_right : Option (Grid 12) := box12134_14_gram23_rightRows.map Grid.ofRows
private theorem box12134_14_gram23_right_eq : splitChild? row12134Orientation.signs box12134_14_gram22_left 0 0 9 10 (164191656871557) true = box12134_14_gram23_right := by decide +kernel

private def box12134_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram23_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394))).map Grid.toRows)
private def box12134_14_gram24_run0 : Option (Grid 12) := box12134_14_gram24_run0Rows.map Grid.ofRows
private theorem box12134_14_gram24_run0_eq : (box12134_14_gram23_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394)) = box12134_14_gram24_run0 := by decide +kernel

private theorem box12134_14_gram24_run : box12134_14_gram23_left.bind (run row12134Orientation.signs 3 0x97bab4a9a394) = box12134_14_gram24_run0 :=
  box12134_14_gram24_run0_eq

private def box12134_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram24_run0 0 0 3 10 (-150701196812419) false).map Grid.toRows)
private def box12134_14_gram24_left : Option (Grid 12) := box12134_14_gram24_leftRows.map Grid.ofRows
private theorem box12134_14_gram24_left_eq : splitChild? row12134Orientation.signs box12134_14_gram24_run0 0 0 3 10 (-150701196812419) false = box12134_14_gram24_left := by decide +kernel

private def box12134_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram24_run0 0 0 3 10 (-150701196812419) true).map Grid.toRows)
private def box12134_14_gram24_right : Option (Grid 12) := box12134_14_gram24_rightRows.map Grid.ofRows
private theorem box12134_14_gram24_right_eq : splitChild? row12134Orientation.signs box12134_14_gram24_run0 0 0 3 10 (-150701196812419) true = box12134_14_gram24_right := by decide +kernel

private def box12134_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram24_left.bind (run row12134Orientation.signs 23 0x4093907340739743704397a19031917440739143403197ba43bab3a7b794b3949783708343a787a3a893a873a173))).map Grid.toRows)
private def box12134_14_gram25_run0 : Option (Grid 12) := box12134_14_gram25_run0Rows.map Grid.ofRows
private theorem box12134_14_gram25_run0_eq : (box12134_14_gram24_left.bind (run row12134Orientation.signs 23 0x4093907340739743704397a19031917440739143403197ba43bab3a7b794b3949783708343a787a3a893a873a173)) = box12134_14_gram25_run0 := by decide +kernel

private theorem box12134_14_gram25_run : box12134_14_gram24_left.bind (run row12134Orientation.signs 23 0x4093907340739743704397a19031917440739143403197ba43bab3a7b794b3949783708343a787a3a893a873a173) = box12134_14_gram25_run0 :=
  box12134_14_gram25_run0_eq

def box12134_14_gram25 : Tree 12 := .close 23 0x4093907340739743704397a19031917440739143403197ba43bab3a7b794b3949783708343a787a3a893a873a173
private theorem box12134_14_gram25_checked : box12134_14_gram25.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram25_run (by decide +kernel)

private def box12134_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram24_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893))).map Grid.toRows)
private def box12134_14_gram26_run0 : Option (Grid 12) := box12134_14_gram26_run0Rows.map Grid.ofRows
private theorem box12134_14_gram26_run0_eq : (box12134_14_gram24_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893)) = box12134_14_gram26_run0 := by decide +kernel

private theorem box12134_14_gram26_run : box12134_14_gram24_right.bind (run row12134Orientation.signs 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893) = box12134_14_gram26_run0 :=
  box12134_14_gram26_run0_eq

def box12134_14_gram26 : Tree 12 := .close 11 0xa04343b9b3a7b794b39497ba43bab794978387a3a893
private theorem box12134_14_gram26_checked : box12134_14_gram26.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram26_run (by decide +kernel)

def box12134_14_gram24 : Tree 12 := .split 3 0x97bab4a9a394 3 10 (-150701196812419) box12134_14_gram25 box12134_14_gram26
private theorem box12134_14_gram24_checked : box12134_14_gram24.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram24_run box12134_14_gram24_left_eq box12134_14_gram24_right_eq box12134_14_gram25_checked box12134_14_gram26_checked

private def box12134_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram23_right.bind (run row12134Orientation.signs 23 0x931091a890a8a895a0859174819397a292319031213095a891a8a89532959174819397ba95ba53a997a595a491a4))).map Grid.toRows)
private def box12134_14_gram27_run0 : Option (Grid 12) := box12134_14_gram27_run0Rows.map Grid.ofRows
private theorem box12134_14_gram27_run0_eq : (box12134_14_gram23_right.bind (run row12134Orientation.signs 23 0x931091a890a8a895a0859174819397a292319031213095a891a8a89532959174819397ba95ba53a997a595a491a4)) = box12134_14_gram27_run0 := by decide +kernel

private theorem box12134_14_gram27_run : box12134_14_gram23_right.bind (run row12134Orientation.signs 23 0x931091a890a8a895a0859174819397a292319031213095a891a8a89532959174819397ba95ba53a997a595a491a4) = box12134_14_gram27_run0 :=
  box12134_14_gram27_run0_eq

def box12134_14_gram27 : Tree 12 := .close 23 0x931091a890a8a895a0859174819397a292319031213095a891a8a89532959174819397ba95ba53a997a595a491a4
private theorem box12134_14_gram27_checked : box12134_14_gram27.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram27_run (by decide +kernel)

def box12134_14_gram23 : Tree 12 := .split 0 0x0 9 10 (164191656871557) box12134_14_gram24 box12134_14_gram27
private theorem box12134_14_gram23_checked : box12134_14_gram23.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram23_run box12134_14_gram23_left_eq box12134_14_gram23_right_eq box12134_14_gram24_checked box12134_14_gram27_checked

private def box12134_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram22_right.bind (run row12134Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12134_14_gram28_run0 : Option (Grid 12) := box12134_14_gram28_run0Rows.map Grid.ofRows
private theorem box12134_14_gram28_run0_eq : (box12134_14_gram22_right.bind (run row12134Orientation.signs 1 0xa394)) = box12134_14_gram28_run0 := by decide +kernel

private theorem box12134_14_gram28_run : box12134_14_gram22_right.bind (run row12134Orientation.signs 1 0xa394) = box12134_14_gram28_run0 :=
  box12134_14_gram28_run0_eq

private def box12134_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram28_run0 0 0 9 10 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram28_left : Option (Grid 12) := box12134_14_gram28_leftRows.map Grid.ofRows
private theorem box12134_14_gram28_left_eq : splitChild? row12134Orientation.signs box12134_14_gram28_run0 0 0 9 10 (164191656871557) false = box12134_14_gram28_left := by decide +kernel

private def box12134_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram28_run0 0 0 9 10 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram28_right : Option (Grid 12) := box12134_14_gram28_rightRows.map Grid.ofRows
private theorem box12134_14_gram28_right_eq : splitChild? row12134Orientation.signs box12134_14_gram28_run0 0 0 9 10 (164191656871557) true = box12134_14_gram28_right := by decide +kernel

private def box12134_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram28_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_14_gram29_run0 : Option (Grid 12) := box12134_14_gram29_run0Rows.map Grid.ofRows
private theorem box12134_14_gram29_run0_eq : (box12134_14_gram28_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_14_gram29_run0 := by decide +kernel

private theorem box12134_14_gram29_run : box12134_14_gram28_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_14_gram29_run0 :=
  box12134_14_gram29_run0_eq

private def box12134_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram29_run0 0 0 3 10 (-154443856384333) false).map Grid.toRows)
private def box12134_14_gram29_left : Option (Grid 12) := box12134_14_gram29_leftRows.map Grid.ofRows
private theorem box12134_14_gram29_left_eq : splitChild? row12134Orientation.signs box12134_14_gram29_run0 0 0 3 10 (-154443856384333) false = box12134_14_gram29_left := by decide +kernel

private def box12134_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram29_run0 0 0 3 10 (-154443856384333) true).map Grid.toRows)
private def box12134_14_gram29_right : Option (Grid 12) := box12134_14_gram29_rightRows.map Grid.ofRows
private theorem box12134_14_gram29_right_eq : splitChild? row12134Orientation.signs box12134_14_gram29_run0 0 0 3 10 (-154443856384333) true = box12134_14_gram29_right := by decide +kernel

private def box12134_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram29_left.bind (run row12134Orientation.signs 15 0x10b9b1a7b1a4b794917497439783874343a184a9a19487a391a3a893a873))).map Grid.toRows)
private def box12134_14_gram30_run0 : Option (Grid 12) := box12134_14_gram30_run0Rows.map Grid.ofRows
private theorem box12134_14_gram30_run0_eq : (box12134_14_gram29_left.bind (run row12134Orientation.signs 15 0x10b9b1a7b1a4b794917497439783874343a184a9a19487a391a3a893a873)) = box12134_14_gram30_run0 := by decide +kernel

private theorem box12134_14_gram30_run : box12134_14_gram29_left.bind (run row12134Orientation.signs 15 0x10b9b1a7b1a4b794917497439783874343a184a9a19487a391a3a893a873) = box12134_14_gram30_run0 :=
  box12134_14_gram30_run0_eq

def box12134_14_gram30 : Tree 12 := .close 15 0x10b9b1a7b1a4b794917497439783874343a184a9a19487a391a3a893a873
private theorem box12134_14_gram30_checked : box12134_14_gram30.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram30_run (by decide +kernel)

private def box12134_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram29_right.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_14_gram31_run0 : Option (Grid 12) := box12134_14_gram31_run0Rows.map Grid.ofRows
private theorem box12134_14_gram31_run0_eq : (box12134_14_gram29_right.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_14_gram31_run0 := by decide +kernel

private theorem box12134_14_gram31_run : box12134_14_gram29_right.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_14_gram31_run0 :=
  box12134_14_gram31_run0_eq

private def box12134_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram31_run0 0 0 3 9 (96485009565133) false).map Grid.toRows)
private def box12134_14_gram31_left : Option (Grid 12) := box12134_14_gram31_leftRows.map Grid.ofRows
private theorem box12134_14_gram31_left_eq : splitChild? row12134Orientation.signs box12134_14_gram31_run0 0 0 3 9 (96485009565133) false = box12134_14_gram31_left := by decide +kernel

private def box12134_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram31_run0 0 0 3 9 (96485009565133) true).map Grid.toRows)
private def box12134_14_gram31_right : Option (Grid 12) := box12134_14_gram31_rightRows.map Grid.ofRows
private theorem box12134_14_gram31_right_eq : splitChild? row12134Orientation.signs box12134_14_gram31_run0 0 0 3 9 (96485009565133) true = box12134_14_gram31_right := by decide +kernel

private def box12134_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram31_left.bind (run row12134Orientation.signs 22 0x97bab79497ba43bab794b39497bab79497ba43bab79497bab79497bab79497bab79497bab794978387a3a893))).map Grid.toRows)
private def box12134_14_gram32_run0 : Option (Grid 12) := box12134_14_gram32_run0Rows.map Grid.ofRows
private theorem box12134_14_gram32_run0_eq : (box12134_14_gram31_left.bind (run row12134Orientation.signs 22 0x97bab79497ba43bab794b39497bab79497ba43bab79497bab79497bab79497bab79497bab794978387a3a893)) = box12134_14_gram32_run0 := by decide +kernel

private theorem box12134_14_gram32_run : box12134_14_gram31_left.bind (run row12134Orientation.signs 22 0x97bab79497ba43bab794b39497bab79497ba43bab79497bab79497bab79497bab79497bab794978387a3a893) = box12134_14_gram32_run0 :=
  box12134_14_gram32_run0_eq

private def box12134_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram32_run0 0 0 9 10 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram32_left : Option (Grid 12) := box12134_14_gram32_leftRows.map Grid.ofRows
private theorem box12134_14_gram32_left_eq : splitChild? row12134Orientation.signs box12134_14_gram32_run0 0 0 9 10 (141622774436082) false = box12134_14_gram32_left := by decide +kernel

private def box12134_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram32_run0 0 0 9 10 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram32_right : Option (Grid 12) := box12134_14_gram32_rightRows.map Grid.ofRows
private theorem box12134_14_gram32_right_eq : splitChild? row12134Orientation.signs box12134_14_gram32_run0 0 0 9 10 (141622774436082) true = box12134_14_gram32_right := by decide +kernel

private def box12134_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram32_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b794b4a9))).map Grid.toRows)
private def box12134_14_gram33_run0 : Option (Grid 12) := box12134_14_gram33_run0Rows.map Grid.ofRows
private theorem box12134_14_gram33_run0_eq : (box12134_14_gram32_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b794b4a9)) = box12134_14_gram33_run0 := by decide +kernel

private theorem box12134_14_gram33_run : box12134_14_gram32_left.bind (run row12134Orientation.signs 4 0x43b9b3a7b794b4a9) = box12134_14_gram33_run0 :=
  box12134_14_gram33_run0_eq

def box12134_14_gram33 : Tree 12 := .close 4 0x43b9b3a7b794b4a9
private theorem box12134_14_gram33_checked : box12134_14_gram33.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram33_run (by decide +kernel)

private def box12134_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram32_right.bind (run row12134Orientation.signs 9 0x91749743914397ba43b9b4a9b3a7b794b394))).map Grid.toRows)
private def box12134_14_gram34_run0 : Option (Grid 12) := box12134_14_gram34_run0Rows.map Grid.ofRows
private theorem box12134_14_gram34_run0_eq : (box12134_14_gram32_right.bind (run row12134Orientation.signs 9 0x91749743914397ba43b9b4a9b3a7b794b394)) = box12134_14_gram34_run0 := by decide +kernel

private theorem box12134_14_gram34_run : box12134_14_gram32_right.bind (run row12134Orientation.signs 9 0x91749743914397ba43b9b4a9b3a7b794b394) = box12134_14_gram34_run0 :=
  box12134_14_gram34_run0_eq

def box12134_14_gram34 : Tree 12 := .close 9 0x91749743914397ba43b9b4a9b3a7b794b394
private theorem box12134_14_gram34_checked : box12134_14_gram34.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram34_run (by decide +kernel)

def box12134_14_gram32 : Tree 12 := .split 22 0x97bab79497ba43bab794b39497bab79497ba43bab79497bab79497bab79497bab79497bab794978387a3a893 9 10 (141622774436082) box12134_14_gram33 box12134_14_gram34
private theorem box12134_14_gram32_checked : box12134_14_gram32.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram32_run box12134_14_gram32_left_eq box12134_14_gram32_right_eq box12134_14_gram33_checked box12134_14_gram34_checked

private def box12134_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram31_right.bind (run row12134Orientation.signs 27 0xa0739031a19491837083817387a3a89090a3a093a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193))).map Grid.toRows)
private def box12134_14_gram35_run0 : Option (Grid 12) := box12134_14_gram35_run0Rows.map Grid.ofRows
private theorem box12134_14_gram35_run0_eq : (box12134_14_gram31_right.bind (run row12134Orientation.signs 27 0xa0739031a19491837083817387a3a89090a3a093a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193)) = box12134_14_gram35_run0 := by decide +kernel

private theorem box12134_14_gram35_run : box12134_14_gram31_right.bind (run row12134Orientation.signs 27 0xa0739031a19491837083817387a3a89090a3a093a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193) = box12134_14_gram35_run0 :=
  box12134_14_gram35_run0_eq

private def box12134_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram35_run0 0 0 9 10 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram35_left : Option (Grid 12) := box12134_14_gram35_leftRows.map Grid.ofRows
private theorem box12134_14_gram35_left_eq : splitChild? row12134Orientation.signs box12134_14_gram35_run0 0 0 9 10 (141622774436082) false = box12134_14_gram35_left := by decide +kernel

private def box12134_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram35_run0 0 0 9 10 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram35_right : Option (Grid 12) := box12134_14_gram35_rightRows.map Grid.ofRows
private theorem box12134_14_gram35_right_eq : splitChild? row12134Orientation.signs box12134_14_gram35_run0 0 0 9 10 (141622774436082) true = box12134_14_gram35_right := by decide +kernel

private def box12134_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram35_left.bind (run row12134Orientation.signs 14 0x907397439043704397a1403197ba43b9b3a7b794978397ba43bab4a9))).map Grid.toRows)
private def box12134_14_gram36_run0 : Option (Grid 12) := box12134_14_gram36_run0Rows.map Grid.ofRows
private theorem box12134_14_gram36_run0_eq : (box12134_14_gram35_left.bind (run row12134Orientation.signs 14 0x907397439043704397a1403197ba43b9b3a7b794978397ba43bab4a9)) = box12134_14_gram36_run0 := by decide +kernel

private theorem box12134_14_gram36_run : box12134_14_gram35_left.bind (run row12134Orientation.signs 14 0x907397439043704397a1403197ba43b9b3a7b794978397ba43bab4a9) = box12134_14_gram36_run0 :=
  box12134_14_gram36_run0_eq

def box12134_14_gram36 : Tree 12 := .close 14 0x907397439043704397a1403197ba43b9b3a7b794978397ba43bab4a9
private theorem box12134_14_gram36_checked : box12134_14_gram36.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram36_run (by decide +kernel)

private def box12134_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram35_right.bind (run row12134Orientation.signs 15 0x7493978397a187a1a89043bab4a991a4a194719490a39783918381a0a890))).map Grid.toRows)
private def box12134_14_gram37_run0 : Option (Grid 12) := box12134_14_gram37_run0Rows.map Grid.ofRows
private theorem box12134_14_gram37_run0_eq : (box12134_14_gram35_right.bind (run row12134Orientation.signs 15 0x7493978397a187a1a89043bab4a991a4a194719490a39783918381a0a890)) = box12134_14_gram37_run0 := by decide +kernel

private theorem box12134_14_gram37_run : box12134_14_gram35_right.bind (run row12134Orientation.signs 15 0x7493978397a187a1a89043bab4a991a4a194719490a39783918381a0a890) = box12134_14_gram37_run0 :=
  box12134_14_gram37_run0_eq

def box12134_14_gram37 : Tree 12 := .close 15 0x7493978397a187a1a89043bab4a991a4a194719490a39783918381a0a890
private theorem box12134_14_gram37_checked : box12134_14_gram37.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram37_run (by decide +kernel)

def box12134_14_gram35 : Tree 12 := .split 27 0xa0739031a19491837083817387a3a89090a3a093a073903191837083817387a3a89090a3a093a073903191837083817387a3a8938193 9 10 (141622774436082) box12134_14_gram36 box12134_14_gram37
private theorem box12134_14_gram35_checked : box12134_14_gram35.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram35_run box12134_14_gram35_left_eq box12134_14_gram35_right_eq box12134_14_gram36_checked box12134_14_gram37_checked

def box12134_14_gram31 : Tree 12 := .split 1 0xb3a7 3 9 (96485009565133) box12134_14_gram32 box12134_14_gram35
private theorem box12134_14_gram31_checked : box12134_14_gram31.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram31_run box12134_14_gram31_left_eq box12134_14_gram31_right_eq box12134_14_gram32_checked box12134_14_gram35_checked

def box12134_14_gram29 : Tree 12 := .split 2 0x97bab4a9 3 10 (-154443856384333) box12134_14_gram30 box12134_14_gram31
private theorem box12134_14_gram29_checked : box12134_14_gram29.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram29_run box12134_14_gram29_left_eq box12134_14_gram29_right_eq box12134_14_gram30_checked box12134_14_gram31_checked

private def box12134_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram28_right.bind (run row12134Orientation.signs 2 0x513053a9))).map Grid.toRows)
private def box12134_14_gram38_run0 : Option (Grid 12) := box12134_14_gram38_run0Rows.map Grid.ofRows
private theorem box12134_14_gram38_run0_eq : (box12134_14_gram28_right.bind (run row12134Orientation.signs 2 0x513053a9)) = box12134_14_gram38_run0 := by decide +kernel

private theorem box12134_14_gram38_run : box12134_14_gram28_right.bind (run row12134Orientation.signs 2 0x513053a9) = box12134_14_gram38_run0 :=
  box12134_14_gram38_run0_eq

def box12134_14_gram38 : Tree 12 := .close 2 0x513053a9
private theorem box12134_14_gram38_checked : box12134_14_gram38.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram38_run (by decide +kernel)

def box12134_14_gram28 : Tree 12 := .split 1 0xa394 9 10 (164191656871557) box12134_14_gram29 box12134_14_gram38
private theorem box12134_14_gram28_checked : box12134_14_gram28.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram28_run box12134_14_gram28_left_eq box12134_14_gram28_right_eq box12134_14_gram29_checked box12134_14_gram38_checked

def box12134_14_gram22 : Tree 12 := .split 1 0x91a4 3 9 (73916127129659) box12134_14_gram23 box12134_14_gram28
private theorem box12134_14_gram22_checked : box12134_14_gram22.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram22_run box12134_14_gram22_left_eq box12134_14_gram22_right_eq box12134_14_gram23_checked box12134_14_gram28_checked

def box12134_14_gram2 : Tree 12 := .split 1 0xa173 9 10 (119053892000608) box12134_14_gram3 box12134_14_gram22
theorem box12134_14_gram2_checked : box12134_14_gram2.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram2_run box12134_14_gram2_left_eq box12134_14_gram2_right_eq box12134_14_gram3_checked box12134_14_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

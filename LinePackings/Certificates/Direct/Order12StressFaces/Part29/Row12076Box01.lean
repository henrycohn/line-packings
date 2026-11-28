module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12076_1_start : Option (Grid 12) := box12076_1_startRows.map Grid.ofRows
private theorem box12076_1_start_eq : (some (angleStart row12076Pattern row12076Cuts (204157319045446, 204526754952379))) = box12076_1_start := by decide +kernel

private def box12076_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_start.bind (run row12076Orientation.signs 8 0xa3b72130b3a732606130a3b760323260))).map Grid.toRows)
private def box12076_1_gram0_run0 : Option (Grid 12) := box12076_1_gram0_run0Rows.map Grid.ofRows
private theorem box12076_1_gram0_run0_eq : (box12076_1_start.bind (run row12076Orientation.signs 8 0xa3b72130b3a732606130a3b760323260)) = box12076_1_gram0_run0 := by decide +kernel

private theorem box12076_1_gram0_run : box12076_1_start.bind (run row12076Orientation.signs 8 0xa3b72130b3a732606130a3b760323260) = box12076_1_gram0_run0 :=
  box12076_1_gram0_run0_eq

private def box12076_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram0_run0 0 0 6 10 (-109603744591010) false).map Grid.toRows)
private def box12076_1_gram0_left : Option (Grid 12) := box12076_1_gram0_leftRows.map Grid.ofRows
private theorem box12076_1_gram0_left_eq : splitChild? row12076Orientation.signs box12076_1_gram0_run0 0 0 6 10 (-109603744591010) false = box12076_1_gram0_left := by decide +kernel

private def box12076_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram0_run0 0 0 6 10 (-109603744591010) true).map Grid.toRows)
private def box12076_1_gram0_right : Option (Grid 12) := box12076_1_gram0_rightRows.map Grid.ofRows
private theorem box12076_1_gram0_right_eq : splitChild? row12076Orientation.signs box12076_1_gram0_run0 0 0 6 10 (-109603744591010) true = box12076_1_gram0_right := by decide +kernel

private def box12076_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_1_gram1_run0 : Option (Grid 12) := box12076_1_gram1_run0Rows.map Grid.ofRows
private theorem box12076_1_gram1_run0_eq : (box12076_1_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba)) = box12076_1_gram1_run0 := by decide +kernel

private theorem box12076_1_gram1_run : box12076_1_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba) = box12076_1_gram1_run0 :=
  box12076_1_gram1_run0_eq

def box12076_1_gram1 : Tree 12 := .close 6 0xa67376baa6b776baa6b776ba
private theorem box12076_1_gram1_checked : box12076_1_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram1_run (by decide +kernel)

private theorem box12076_1_gram2_run : box12076_1_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram0_right

private def box12076_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram0_right 0 0 8 10 (-104140002608186) false).map Grid.toRows)
private def box12076_1_gram2_left : Option (Grid 12) := box12076_1_gram2_leftRows.map Grid.ofRows
private theorem box12076_1_gram2_left_eq : splitChild? row12076Orientation.signs box12076_1_gram0_right 0 0 8 10 (-104140002608186) false = box12076_1_gram2_left := by decide +kernel

private def box12076_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram0_right 0 0 8 10 (-104140002608186) true).map Grid.toRows)
private def box12076_1_gram2_right : Option (Grid 12) := box12076_1_gram2_rightRows.map Grid.ofRows
private theorem box12076_1_gram2_right_eq : splitChild? row12076Orientation.signs box12076_1_gram0_right 0 0 8 10 (-104140002608186) true = box12076_1_gram2_right := by decide +kernel

private theorem box12076_1_gram3_run : box12076_1_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram2_left

private def box12076_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram2_left 0 0 6 10 (-62142239410325) false).map Grid.toRows)
private def box12076_1_gram3_left : Option (Grid 12) := box12076_1_gram3_leftRows.map Grid.ofRows
private theorem box12076_1_gram3_left_eq : splitChild? row12076Orientation.signs box12076_1_gram2_left 0 0 6 10 (-62142239410325) false = box12076_1_gram3_left := by decide +kernel

private def box12076_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram2_left 0 0 6 10 (-62142239410325) true).map Grid.toRows)
private def box12076_1_gram3_right : Option (Grid 12) := box12076_1_gram3_rightRows.map Grid.ofRows
private theorem box12076_1_gram3_right_eq : splitChild? row12076Orientation.signs box12076_1_gram2_left 0 0 6 10 (-62142239410325) true = box12076_1_gram3_right := by decide +kernel

private def box12076_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_1_gram4_run0 : Option (Grid 12) := box12076_1_gram4_run0Rows.map Grid.ofRows
private theorem box12076_1_gram4_run0_eq : (box12076_1_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_1_gram4_run0 := by decide +kernel

private theorem box12076_1_gram4_run : box12076_1_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_1_gram4_run0 :=
  box12076_1_gram4_run0_eq

def box12076_1_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_1_gram4_checked : box12076_1_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram4_run (by decide +kernel)

private theorem box12076_1_gram5_run : box12076_1_gram3_right.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram3_right :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram3_right

private def box12076_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram3_right 0 0 8 10 (-141543404007840) false).map Grid.toRows)
private def box12076_1_gram5_left : Option (Grid 12) := box12076_1_gram5_leftRows.map Grid.ofRows
private theorem box12076_1_gram5_left_eq : splitChild? row12076Orientation.signs box12076_1_gram3_right 0 0 8 10 (-141543404007840) false = box12076_1_gram5_left := by decide +kernel

private def box12076_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram3_right 0 0 8 10 (-141543404007840) true).map Grid.toRows)
private def box12076_1_gram5_right : Option (Grid 12) := box12076_1_gram5_rightRows.map Grid.ofRows
private theorem box12076_1_gram5_right_eq : splitChild? row12076Orientation.signs box12076_1_gram3_right 0 0 8 10 (-141543404007840) true = box12076_1_gram5_right := by decide +kernel

private def box12076_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram5_left.bind (run row12076Orientation.signs 24 0x4320421043baa3b7b3a742b632a6a285a683a863b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285))).map Grid.toRows)
private def box12076_1_gram6_run0 : Option (Grid 12) := box12076_1_gram6_run0Rows.map Grid.ofRows
private theorem box12076_1_gram6_run0_eq : (box12076_1_gram5_left.bind (run row12076Orientation.signs 24 0x4320421043baa3b7b3a742b632a6a285a683a863b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285)) = box12076_1_gram6_run0 := by decide +kernel

private theorem box12076_1_gram6_run : box12076_1_gram5_left.bind (run row12076Orientation.signs 24 0x4320421043baa3b7b3a742b632a6a285a683a863b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285) = box12076_1_gram6_run0 :=
  box12076_1_gram6_run0_eq

def box12076_1_gram6 : Tree 12 := .close 24 0x4320421043baa3b7b3a742b632a6a285a683a863b263403143bab4a864a86498a3b7b3a782a6a386b28684a582a5a285
private theorem box12076_1_gram6_checked : box12076_1_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram6_run (by decide +kernel)

private theorem box12076_1_gram7_run : box12076_1_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram5_right

private def box12076_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram5_right 0 0 6 10 (-38411486819983) false).map Grid.toRows)
private def box12076_1_gram7_left : Option (Grid 12) := box12076_1_gram7_leftRows.map Grid.ofRows
private theorem box12076_1_gram7_left_eq : splitChild? row12076Orientation.signs box12076_1_gram5_right 0 0 6 10 (-38411486819983) false = box12076_1_gram7_left := by decide +kernel

private def box12076_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram5_right 0 0 6 10 (-38411486819983) true).map Grid.toRows)
private def box12076_1_gram7_right : Option (Grid 12) := box12076_1_gram7_rightRows.map Grid.ofRows
private theorem box12076_1_gram7_right_eq : splitChild? row12076Orientation.signs box12076_1_gram5_right 0 0 6 10 (-38411486819983) true = box12076_1_gram7_right := by decide +kernel

private def box12076_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386))).map Grid.toRows)
private def box12076_1_gram8_run0 : Option (Grid 12) := box12076_1_gram8_run0Rows.map Grid.ofRows
private theorem box12076_1_gram8_run0_eq : (box12076_1_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386)) = box12076_1_gram8_run0 := by decide +kernel

private theorem box12076_1_gram8_run : box12076_1_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386) = box12076_1_gram8_run0 :=
  box12076_1_gram8_run0_eq

def box12076_1_gram8 : Tree 12 := .close 5 0x63a7a386a67376baa386
private theorem box12076_1_gram8_checked : box12076_1_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram8_run (by decide +kernel)

private def box12076_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram7_right.bind (run row12076Orientation.signs 27 0xa19491a2a19491a261302130a19491a260323210a19491a2a19491a2a19491a221303210213093a632a6a376a28597a476ba82a6a986))).map Grid.toRows)
private def box12076_1_gram9_run0 : Option (Grid 12) := box12076_1_gram9_run0Rows.map Grid.ofRows
private theorem box12076_1_gram9_run0_eq : (box12076_1_gram7_right.bind (run row12076Orientation.signs 27 0xa19491a2a19491a261302130a19491a260323210a19491a2a19491a2a19491a221303210213093a632a6a376a28597a476ba82a6a986)) = box12076_1_gram9_run0 := by decide +kernel

private theorem box12076_1_gram9_run : box12076_1_gram7_right.bind (run row12076Orientation.signs 27 0xa19491a2a19491a261302130a19491a260323210a19491a2a19491a2a19491a221303210213093a632a6a376a28597a476ba82a6a986) = box12076_1_gram9_run0 :=
  box12076_1_gram9_run0_eq

private def box12076_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram9_run0 0 0 8 10 (-122841703308013) false).map Grid.toRows)
private def box12076_1_gram9_left : Option (Grid 12) := box12076_1_gram9_leftRows.map Grid.ofRows
private theorem box12076_1_gram9_left_eq : splitChild? row12076Orientation.signs box12076_1_gram9_run0 0 0 8 10 (-122841703308013) false = box12076_1_gram9_left := by decide +kernel

private def box12076_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram9_run0 0 0 8 10 (-122841703308013) true).map Grid.toRows)
private def box12076_1_gram9_right : Option (Grid 12) := box12076_1_gram9_rightRows.map Grid.ofRows
private theorem box12076_1_gram9_right_eq : splitChild? row12076Orientation.signs box12076_1_gram9_run0 0 0 8 10 (-122841703308013) true = box12076_1_gram9_right := by decide +kernel

private def box12076_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram9_left.bind (run row12076Orientation.signs 7 0xa19491a2a192213032a6a986a285))).map Grid.toRows)
private def box12076_1_gram10_run0 : Option (Grid 12) := box12076_1_gram10_run0Rows.map Grid.ofRows
private theorem box12076_1_gram10_run0_eq : (box12076_1_gram9_left.bind (run row12076Orientation.signs 7 0xa19491a2a192213032a6a986a285)) = box12076_1_gram10_run0 := by decide +kernel

private theorem box12076_1_gram10_run : box12076_1_gram9_left.bind (run row12076Orientation.signs 7 0xa19491a2a192213032a6a986a285) = box12076_1_gram10_run0 :=
  box12076_1_gram10_run0_eq

def box12076_1_gram10 : Tree 12 := .close 7 0xa19491a2a192213032a6a986a285
private theorem box12076_1_gram10_checked : box12076_1_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram10_run (by decide +kernel)

private def box12076_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram9_right.bind (run row12076Orientation.signs 14 0xa196a176a19461949174978391a2974187ba64a997a6a986a19491a2))).map Grid.toRows)
private def box12076_1_gram11_run0 : Option (Grid 12) := box12076_1_gram11_run0Rows.map Grid.ofRows
private theorem box12076_1_gram11_run0_eq : (box12076_1_gram9_right.bind (run row12076Orientation.signs 14 0xa196a176a19461949174978391a2974187ba64a997a6a986a19491a2)) = box12076_1_gram11_run0 := by decide +kernel

private theorem box12076_1_gram11_run : box12076_1_gram9_right.bind (run row12076Orientation.signs 14 0xa196a176a19461949174978391a2974187ba64a997a6a986a19491a2) = box12076_1_gram11_run0 :=
  box12076_1_gram11_run0_eq

def box12076_1_gram11 : Tree 12 := .close 14 0xa196a176a19461949174978391a2974187ba64a997a6a986a19491a2
private theorem box12076_1_gram11_checked : box12076_1_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12076_1_gram11_run (by decide +kernel)

def box12076_1_gram9 : Tree 12 := .split 27 0xa19491a2a19491a261302130a19491a260323210a19491a2a19491a2a19491a221303210213093a632a6a376a28597a476ba82a6a986 8 10 (-122841703308013) box12076_1_gram10 box12076_1_gram11
private theorem box12076_1_gram9_checked : box12076_1_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram9_run box12076_1_gram9_left_eq box12076_1_gram9_right_eq box12076_1_gram10_checked box12076_1_gram11_checked

def box12076_1_gram7 : Tree 12 := .split 0 0x0 6 10 (-38411486819983) box12076_1_gram8 box12076_1_gram9
private theorem box12076_1_gram7_checked : box12076_1_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram7_run box12076_1_gram7_left_eq box12076_1_gram7_right_eq box12076_1_gram8_checked box12076_1_gram9_checked

def box12076_1_gram5 : Tree 12 := .split 0 0x0 8 10 (-141543404007840) box12076_1_gram6 box12076_1_gram7
private theorem box12076_1_gram5_checked : box12076_1_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram5_run box12076_1_gram5_left_eq box12076_1_gram5_right_eq box12076_1_gram6_checked box12076_1_gram7_checked

def box12076_1_gram3 : Tree 12 := .split 0 0x0 6 10 (-62142239410325) box12076_1_gram4 box12076_1_gram5
private theorem box12076_1_gram3_checked : box12076_1_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_1_gram3_run box12076_1_gram3_left_eq box12076_1_gram3_right_eq box12076_1_gram4_checked box12076_1_gram5_checked

private theorem box12076_1_gram12_run : box12076_1_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram2_right

private def box12076_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram2_right 0 0 6 10 (-62142239410325) false).map Grid.toRows)
private def box12076_1_gram12_left : Option (Grid 12) := box12076_1_gram12_leftRows.map Grid.ofRows
private theorem box12076_1_gram12_left_eq : splitChild? row12076Orientation.signs box12076_1_gram2_right 0 0 6 10 (-62142239410325) false = box12076_1_gram12_left := by decide +kernel

private def box12076_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram2_right 0 0 6 10 (-62142239410325) true).map Grid.toRows)
private def box12076_1_gram12_right : Option (Grid 12) := box12076_1_gram12_rightRows.map Grid.ofRows
private theorem box12076_1_gram12_right_eq : splitChild? row12076Orientation.signs box12076_1_gram2_right 0 0 6 10 (-62142239410325) true = box12076_1_gram12_right := by decide +kernel

private def box12076_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram12_left.bind (run row12076Orientation.signs 32 0x76437640431064988496437664a36473706360324031647032604310649884964376607440316470431043767063603240316470326043106074403143104031a3764376706376ba))).map Grid.toRows)
private def box12076_1_gram13_run0 : Option (Grid 12) := box12076_1_gram13_run0Rows.map Grid.ofRows
private theorem box12076_1_gram13_run0_eq : (box12076_1_gram12_left.bind (run row12076Orientation.signs 32 0x76437640431064988496437664a36473706360324031647032604310649884964376607440316470431043767063603240316470326043106074403143104031a3764376706376ba)) = box12076_1_gram13_run0 := by decide +kernel

private def box12076_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram13_run0.bind (run row12076Orientation.signs 4 0x7643764043106498))).map Grid.toRows)
private def box12076_1_gram13_run32 : Option (Grid 12) := box12076_1_gram13_run32Rows.map Grid.ofRows
private theorem box12076_1_gram13_run32_eq : (box12076_1_gram13_run0.bind (run row12076Orientation.signs 4 0x7643764043106498)) = box12076_1_gram13_run32 := by decide +kernel

private theorem box12076_1_gram13_run : box12076_1_gram12_left.bind (run row12076Orientation.signs 36 0x76437640431064988496437664a36473706360324031647032604310649884964376607440316470431043767063603240316470326043106074403143104031a3764376706376ba) = box12076_1_gram13_run32 :=
  run_from_eq row12076Orientation.signs 32 4 0x76437640431064988496437664a36473706360324031647032604310649884964376607440316470431043767063603240316470326043106074403143104031a3764376706376ba box12076_1_gram13_run0_eq (box12076_1_gram13_run32_eq)

def box12076_1_gram13 : Tree 12 := .close 36 0x76437640431064988496437664a36473706360324031647032604310649884964376607440316470431043767063603240316470326043106074403143104031a3764376706376ba
private theorem box12076_1_gram13_checked : box12076_1_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram13_run (by decide +kernel)

private theorem box12076_1_gram14_run : box12076_1_gram12_right.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram12_right :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram12_right

private def box12076_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram12_right 0 0 8 10 (-59410368418913) false).map Grid.toRows)
private def box12076_1_gram14_left : Option (Grid 12) := box12076_1_gram14_leftRows.map Grid.ofRows
private theorem box12076_1_gram14_left_eq : splitChild? row12076Orientation.signs box12076_1_gram12_right 0 0 8 10 (-59410368418913) false = box12076_1_gram14_left := by decide +kernel

private def box12076_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram12_right 0 0 8 10 (-59410368418913) true).map Grid.toRows)
private def box12076_1_gram14_right : Option (Grid 12) := box12076_1_gram14_rightRows.map Grid.ofRows
private theorem box12076_1_gram14_right_eq : splitChild? row12076Orientation.signs box12076_1_gram12_right 0 0 8 10 (-59410368418913) true = box12076_1_gram14_right := by decide +kernel

private theorem box12076_1_gram15_run : box12076_1_gram14_left.bind (run row12076Orientation.signs 0 0x0) = box12076_1_gram14_left :=
  run_from_zero row12076Orientation.signs 0 box12076_1_gram14_left

private def box12076_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram14_left 0 0 6 10 (-38411486819983) false).map Grid.toRows)
private def box12076_1_gram15_left : Option (Grid 12) := box12076_1_gram15_leftRows.map Grid.ofRows
private theorem box12076_1_gram15_left_eq : splitChild? row12076Orientation.signs box12076_1_gram14_left 0 0 6 10 (-38411486819983) false = box12076_1_gram15_left := by decide +kernel

private def box12076_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram14_left 0 0 6 10 (-38411486819983) true).map Grid.toRows)
private def box12076_1_gram15_right : Option (Grid 12) := box12076_1_gram15_rightRows.map Grid.ofRows
private theorem box12076_1_gram15_right_eq : splitChild? row12076Orientation.signs box12076_1_gram14_left 0 0 6 10 (-38411486819983) true = box12076_1_gram15_right := by decide +kernel

private def box12076_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram15_left.bind (run row12076Orientation.signs 25 0x612061a7219771a6729591a461a4a194607475a370639172403197a643a672a6a376a17661a4726397ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_1_gram16_run0 : Option (Grid 12) := box12076_1_gram16_run0Rows.map Grid.ofRows
private theorem box12076_1_gram16_run0_eq : (box12076_1_gram15_left.bind (run row12076Orientation.signs 25 0x612061a7219771a6729591a461a4a194607475a370639172403197a643a672a6a376a17661a4726397ba76ba64a9b9a6a986)) = box12076_1_gram16_run0 := by decide +kernel

private theorem box12076_1_gram16_run : box12076_1_gram15_left.bind (run row12076Orientation.signs 25 0x612061a7219771a6729591a461a4a194607475a370639172403197a643a672a6a376a17661a4726397ba76ba64a9b9a6a986) = box12076_1_gram16_run0 :=
  box12076_1_gram16_run0_eq

def box12076_1_gram16 : Tree 12 := .close 25 0x612061a7219771a6729591a461a4a194607475a370639172403197a643a672a6a376a17661a4726397ba76ba64a9b9a6a986
private theorem box12076_1_gram16_checked : box12076_1_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram16_run (by decide +kernel)

private def box12076_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram15_right.bind (run row12076Orientation.signs 21 0x6431641043a6a37661746074403176406130431060747064603240314310403143a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_1_gram17_run0 : Option (Grid 12) := box12076_1_gram17_run0Rows.map Grid.ofRows
private theorem box12076_1_gram17_run0_eq : (box12076_1_gram15_right.bind (run row12076Orientation.signs 21 0x6431641043a6a37661746074403176406130431060747064603240314310403143a6a37676ba64a9a986)) = box12076_1_gram17_run0 := by decide +kernel

private theorem box12076_1_gram17_run : box12076_1_gram15_right.bind (run row12076Orientation.signs 21 0x6431641043a6a37661746074403176406130431060747064603240314310403143a6a37676ba64a9a986) = box12076_1_gram17_run0 :=
  box12076_1_gram17_run0_eq

def box12076_1_gram17 : Tree 12 := .close 21 0x6431641043a6a37661746074403176406130431060747064603240314310403143a6a37676ba64a9a986
private theorem box12076_1_gram17_checked : box12076_1_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12076_1_gram17_run (by decide +kernel)

def box12076_1_gram15 : Tree 12 := .split 0 0x0 6 10 (-38411486819983) box12076_1_gram16 box12076_1_gram17
private theorem box12076_1_gram15_checked : box12076_1_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_1_gram15_run box12076_1_gram15_left_eq box12076_1_gram15_right_eq box12076_1_gram16_checked box12076_1_gram17_checked

private def box12076_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram14_right.bind (run row12076Orientation.signs 9 0x64a9a96464a9a96464a991a4a96464a9a986))).map Grid.toRows)
private def box12076_1_gram18_run0 : Option (Grid 12) := box12076_1_gram18_run0Rows.map Grid.ofRows
private theorem box12076_1_gram18_run0_eq : (box12076_1_gram14_right.bind (run row12076Orientation.signs 9 0x64a9a96464a9a96464a991a4a96464a9a986)) = box12076_1_gram18_run0 := by decide +kernel

private theorem box12076_1_gram18_run : box12076_1_gram14_right.bind (run row12076Orientation.signs 9 0x64a9a96464a9a96464a991a4a96464a9a986) = box12076_1_gram18_run0 :=
  box12076_1_gram18_run0_eq

private def box12076_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram18_run0 0 0 6 10 (-38411486819983) false).map Grid.toRows)
private def box12076_1_gram18_left : Option (Grid 12) := box12076_1_gram18_leftRows.map Grid.ofRows
private theorem box12076_1_gram18_left_eq : splitChild? row12076Orientation.signs box12076_1_gram18_run0 0 0 6 10 (-38411486819983) false = box12076_1_gram18_left := by decide +kernel

private def box12076_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_1_gram18_run0 0 0 6 10 (-38411486819983) true).map Grid.toRows)
private def box12076_1_gram18_right : Option (Grid 12) := box12076_1_gram18_rightRows.map Grid.ofRows
private theorem box12076_1_gram18_right_eq : splitChild? row12076Orientation.signs box12076_1_gram18_run0 0 0 6 10 (-38411486819983) true = box12076_1_gram18_right := by decide +kernel

private def box12076_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram18_left.bind (run row12076Orientation.signs 11 0x619491746174764197ba76ba64a9b9a697a6a98661a4))).map Grid.toRows)
private def box12076_1_gram19_run0 : Option (Grid 12) := box12076_1_gram19_run0Rows.map Grid.ofRows
private theorem box12076_1_gram19_run0_eq : (box12076_1_gram18_left.bind (run row12076Orientation.signs 11 0x619491746174764197ba76ba64a9b9a697a6a98661a4)) = box12076_1_gram19_run0 := by decide +kernel

private theorem box12076_1_gram19_run : box12076_1_gram18_left.bind (run row12076Orientation.signs 11 0x619491746174764197ba76ba64a9b9a697a6a98661a4) = box12076_1_gram19_run0 :=
  box12076_1_gram19_run0_eq

def box12076_1_gram19 : Tree 12 := .close 11 0x619491746174764197ba76ba64a9b9a697a6a98661a4
private theorem box12076_1_gram19_checked : box12076_1_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box12076_1_gram19_run (by decide +kernel)

private def box12076_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_1_gram18_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964))).map Grid.toRows)
private def box12076_1_gram20_run0 : Option (Grid 12) := box12076_1_gram20_run0Rows.map Grid.ofRows
private theorem box12076_1_gram20_run0_eq : (box12076_1_gram18_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964)) = box12076_1_gram20_run0 := by decide +kernel

private theorem box12076_1_gram20_run : box12076_1_gram18_right.bind (run row12076Orientation.signs 9 0x61949174617497ba76ba64a9b9a6a986a964) = box12076_1_gram20_run0 :=
  box12076_1_gram20_run0_eq

def box12076_1_gram20 : Tree 12 := .close 9 0x61949174617497ba76ba64a9b9a6a986a964
private theorem box12076_1_gram20_checked : box12076_1_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box12076_1_gram20_run (by decide +kernel)

def box12076_1_gram18 : Tree 12 := .split 9 0x64a9a96464a9a96464a991a4a96464a9a986 6 10 (-38411486819983) box12076_1_gram19 box12076_1_gram20
private theorem box12076_1_gram18_checked : box12076_1_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram18_run box12076_1_gram18_left_eq box12076_1_gram18_right_eq box12076_1_gram19_checked box12076_1_gram20_checked

def box12076_1_gram14 : Tree 12 := .split 0 0x0 8 10 (-59410368418913) box12076_1_gram15 box12076_1_gram18
private theorem box12076_1_gram14_checked : box12076_1_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram14_run box12076_1_gram14_left_eq box12076_1_gram14_right_eq box12076_1_gram15_checked box12076_1_gram18_checked

def box12076_1_gram12 : Tree 12 := .split 0 0x0 6 10 (-62142239410325) box12076_1_gram13 box12076_1_gram14
private theorem box12076_1_gram12_checked : box12076_1_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram12_run box12076_1_gram12_left_eq box12076_1_gram12_right_eq box12076_1_gram13_checked box12076_1_gram14_checked

def box12076_1_gram2 : Tree 12 := .split 0 0x0 8 10 (-104140002608186) box12076_1_gram3 box12076_1_gram12
private theorem box12076_1_gram2_checked : box12076_1_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_1_gram2_run box12076_1_gram2_left_eq box12076_1_gram2_right_eq box12076_1_gram3_checked box12076_1_gram12_checked

def box12076_1_gram0 : Tree 12 := .split 8 0xa3b72130b3a732606130a3b760323260 6 10 (-109603744591010) box12076_1_gram1 box12076_1_gram2
private theorem box12076_1_gram0_checked : box12076_1_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_1_start = true :=
  Tree.checkToFrom_split_eq box12076_1_gram0_run box12076_1_gram0_left_eq box12076_1_gram0_right_eq box12076_1_gram1_checked box12076_1_gram2_checked

def box12076_1 : CoherenceTree 12 := .box box12076_1_gram0

theorem box12076_1_checked : box12076_1.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12076_1_gram0)
    box12076_1_start_eq box12076_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

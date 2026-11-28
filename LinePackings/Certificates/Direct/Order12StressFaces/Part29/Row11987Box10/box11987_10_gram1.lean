module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box10.Bounds

/-! # Gram checks for row 11987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_10_gram1_run : box11987_10_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_10_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_10_gram0_left

private def box11987_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram0_left 0 0 0 7 (117307613874111) false).map Grid.toRows)
private def box11987_10_gram1_left : Option (Grid 12) := box11987_10_gram1_leftRows.map Grid.ofRows
private theorem box11987_10_gram1_left_eq : splitChild? row11987Orientation.signs box11987_10_gram0_left 0 0 0 7 (117307613874111) false = box11987_10_gram1_left := by decide +kernel

private def box11987_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram0_left 0 0 0 7 (117307613874111) true).map Grid.toRows)
private def box11987_10_gram1_right : Option (Grid 12) := box11987_10_gram1_rightRows.map Grid.ofRows
private theorem box11987_10_gram1_right_eq : splitChild? row11987Orientation.signs box11987_10_gram0_left 0 0 0 7 (117307613874111) true = box11987_10_gram1_right := by decide +kernel

private def box11987_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_10_gram2_run0 : Option (Grid 12) := box11987_10_gram2_run0Rows.map Grid.ofRows
private theorem box11987_10_gram2_run0_eq : (box11987_10_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_10_gram2_run0 := by decide +kernel

private theorem box11987_10_gram2_run : box11987_10_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_10_gram2_run0 :=
  box11987_10_gram2_run0_eq

private def box11987_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram2_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11987_10_gram2_left : Option (Grid 12) := box11987_10_gram2_leftRows.map Grid.ofRows
private theorem box11987_10_gram2_left_eq : splitChild? row11987Orientation.signs box11987_10_gram2_run0 0 0 0 5 (68964585593736) false = box11987_10_gram2_left := by decide +kernel

private def box11987_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram2_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11987_10_gram2_right : Option (Grid 12) := box11987_10_gram2_rightRows.map Grid.ofRows
private theorem box11987_10_gram2_right_eq : splitChild? row11987Orientation.signs box11987_10_gram2_run0 0 0 0 5 (68964585593736) true = box11987_10_gram2_right := by decide +kernel

private def box11987_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram2_left.bind (run row11987Orientation.signs 1 0xb052))).map Grid.toRows)
private def box11987_10_gram3_run0 : Option (Grid 12) := box11987_10_gram3_run0Rows.map Grid.ofRows
private theorem box11987_10_gram3_run0_eq : (box11987_10_gram2_left.bind (run row11987Orientation.signs 1 0xb052)) = box11987_10_gram3_run0 := by decide +kernel

private theorem box11987_10_gram3_run : box11987_10_gram2_left.bind (run row11987Orientation.signs 1 0xb052) = box11987_10_gram3_run0 :=
  box11987_10_gram3_run0_eq

private def box11987_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram3_run0 0 0 0 7 (72952897137226) false).map Grid.toRows)
private def box11987_10_gram3_left : Option (Grid 12) := box11987_10_gram3_leftRows.map Grid.ofRows
private theorem box11987_10_gram3_left_eq : splitChild? row11987Orientation.signs box11987_10_gram3_run0 0 0 0 7 (72952897137226) false = box11987_10_gram3_left := by decide +kernel

private def box11987_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram3_run0 0 0 0 7 (72952897137226) true).map Grid.toRows)
private def box11987_10_gram3_right : Option (Grid 12) := box11987_10_gram3_rightRows.map Grid.ofRows
private theorem box11987_10_gram3_right_eq : splitChild? row11987Orientation.signs box11987_10_gram3_run0 0 0 0 7 (72952897137226) true = box11987_10_gram3_right := by decide +kernel

private def box11987_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_10_gram4_run0 : Option (Grid 12) := box11987_10_gram4_run0Rows.map Grid.ofRows
private theorem box11987_10_gram4_run0_eq : (box11987_10_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_10_gram4_run0 := by decide +kernel

private theorem box11987_10_gram4_run : box11987_10_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_10_gram4_run0 :=
  box11987_10_gram4_run0_eq

def box11987_10_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_10_gram4_checked : box11987_10_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram4_run (by decide +kernel)

private def box11987_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram3_right.bind (run row11987Orientation.signs 10 0xa0b7b05442714210548084702130407132707130))).map Grid.toRows)
private def box11987_10_gram5_run0 : Option (Grid 12) := box11987_10_gram5_run0Rows.map Grid.ofRows
private theorem box11987_10_gram5_run0_eq : (box11987_10_gram3_right.bind (run row11987Orientation.signs 10 0xa0b7b05442714210548084702130407132707130)) = box11987_10_gram5_run0 := by decide +kernel

private theorem box11987_10_gram5_run : box11987_10_gram3_right.bind (run row11987Orientation.signs 10 0xa0b7b05442714210548084702130407132707130) = box11987_10_gram5_run0 :=
  box11987_10_gram5_run0_eq

private def box11987_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram5_run0 0 0 0 5 (46685152228993) false).map Grid.toRows)
private def box11987_10_gram5_left : Option (Grid 12) := box11987_10_gram5_leftRows.map Grid.ofRows
private theorem box11987_10_gram5_left_eq : splitChild? row11987Orientation.signs box11987_10_gram5_run0 0 0 0 5 (46685152228993) false = box11987_10_gram5_left := by decide +kernel

private def box11987_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram5_run0 0 0 0 5 (46685152228993) true).map Grid.toRows)
private def box11987_10_gram5_right : Option (Grid 12) := box11987_10_gram5_rightRows.map Grid.ofRows
private theorem box11987_10_gram5_right_eq : splitChild? row11987Orientation.signs box11987_10_gram5_run0 0 0 0 5 (46685152228993) true = box11987_10_gram5_right := by decide +kernel

private def box11987_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram5_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_10_gram6_run0 : Option (Grid 12) := box11987_10_gram6_run0Rows.map Grid.ofRows
private theorem box11987_10_gram6_run0_eq : (box11987_10_gram5_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_10_gram6_run0 := by decide +kernel

private theorem box11987_10_gram6_run : box11987_10_gram5_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_10_gram6_run0 :=
  box11987_10_gram6_run0_eq

def box11987_10_gram6 : Tree 12 := .close 2 0x74505420
private theorem box11987_10_gram6_checked : box11987_10_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram6_run (by decide +kernel)

private def box11987_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram5_right.bind (run row11987Orientation.signs 4 0xa087548084708750))).map Grid.toRows)
private def box11987_10_gram7_run0 : Option (Grid 12) := box11987_10_gram7_run0Rows.map Grid.ofRows
private theorem box11987_10_gram7_run0_eq : (box11987_10_gram5_right.bind (run row11987Orientation.signs 4 0xa087548084708750)) = box11987_10_gram7_run0 := by decide +kernel

private theorem box11987_10_gram7_run : box11987_10_gram5_right.bind (run row11987Orientation.signs 4 0xa087548084708750) = box11987_10_gram7_run0 :=
  box11987_10_gram7_run0_eq

private def box11987_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram7_run0 0 0 0 7 (95130255505668) false).map Grid.toRows)
private def box11987_10_gram7_left : Option (Grid 12) := box11987_10_gram7_leftRows.map Grid.ofRows
private theorem box11987_10_gram7_left_eq : splitChild? row11987Orientation.signs box11987_10_gram7_run0 0 0 0 7 (95130255505668) false = box11987_10_gram7_left := by decide +kernel

private def box11987_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram7_run0 0 0 0 7 (95130255505668) true).map Grid.toRows)
private def box11987_10_gram7_right : Option (Grid 12) := box11987_10_gram7_rightRows.map Grid.ofRows
private theorem box11987_10_gram7_right_eq : splitChild? row11987Orientation.signs box11987_10_gram7_run0 0 0 0 7 (95130255505668) true = box11987_10_gram7_right := by decide +kernel

private def box11987_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram7_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_10_gram8_run0 : Option (Grid 12) := box11987_10_gram8_run0Rows.map Grid.ofRows
private theorem box11987_10_gram8_run0_eq : (box11987_10_gram7_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_10_gram8_run0 := by decide +kernel

private theorem box11987_10_gram8_run : box11987_10_gram7_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_10_gram8_run0 :=
  box11987_10_gram8_run0_eq

def box11987_10_gram8 : Tree 12 := .close 1 0x7450
private theorem box11987_10_gram8_checked : box11987_10_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram8_run (by decide +kernel)

private def box11987_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram7_right.bind (run row11987Orientation.signs 8 0x4310407554a04370a075a07440717130))).map Grid.toRows)
private def box11987_10_gram9_run0 : Option (Grid 12) := box11987_10_gram9_run0Rows.map Grid.ofRows
private theorem box11987_10_gram9_run0_eq : (box11987_10_gram7_right.bind (run row11987Orientation.signs 8 0x4310407554a04370a075a07440717130)) = box11987_10_gram9_run0 := by decide +kernel

private theorem box11987_10_gram9_run : box11987_10_gram7_right.bind (run row11987Orientation.signs 8 0x4310407554a04370a075a07440717130) = box11987_10_gram9_run0 :=
  box11987_10_gram9_run0_eq

def box11987_10_gram9 : Tree 12 := .close 8 0x4310407554a04370a075a07440717130
private theorem box11987_10_gram9_checked : box11987_10_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram9_run (by decide +kernel)

def box11987_10_gram7 : Tree 12 := .split 4 0xa087548084708750 0 7 (95130255505668) box11987_10_gram8 box11987_10_gram9
private theorem box11987_10_gram7_checked : box11987_10_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram7_run box11987_10_gram7_left_eq box11987_10_gram7_right_eq box11987_10_gram8_checked box11987_10_gram9_checked

def box11987_10_gram5 : Tree 12 := .split 10 0xa0b7b05442714210548084702130407132707130 0 5 (46685152228993) box11987_10_gram6 box11987_10_gram7
private theorem box11987_10_gram5_checked : box11987_10_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram5_run box11987_10_gram5_left_eq box11987_10_gram5_right_eq box11987_10_gram6_checked box11987_10_gram7_checked

def box11987_10_gram3 : Tree 12 := .split 1 0xb052 0 7 (72952897137226) box11987_10_gram4 box11987_10_gram5
private theorem box11987_10_gram3_checked : box11987_10_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram3_run box11987_10_gram3_left_eq box11987_10_gram3_right_eq box11987_10_gram4_checked box11987_10_gram5_checked

private def box11987_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075))).map Grid.toRows)
private def box11987_10_gram10_run0 : Option (Grid 12) := box11987_10_gram10_run0Rows.map Grid.ofRows
private theorem box11987_10_gram10_run0_eq : (box11987_10_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075)) = box11987_10_gram10_run0 := by decide +kernel

private theorem box11987_10_gram10_run : box11987_10_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075) = box11987_10_gram10_run0 :=
  box11987_10_gram10_run0_eq

private def box11987_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram10_run0 0 0 0 7 (72952897137226) false).map Grid.toRows)
private def box11987_10_gram10_left : Option (Grid 12) := box11987_10_gram10_leftRows.map Grid.ofRows
private theorem box11987_10_gram10_left_eq : splitChild? row11987Orientation.signs box11987_10_gram10_run0 0 0 0 7 (72952897137226) false = box11987_10_gram10_left := by decide +kernel

private def box11987_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram10_run0 0 0 0 7 (72952897137226) true).map Grid.toRows)
private def box11987_10_gram10_right : Option (Grid 12) := box11987_10_gram10_rightRows.map Grid.ofRows
private theorem box11987_10_gram10_right_eq : splitChild? row11987Orientation.signs box11987_10_gram10_run0 0 0 0 7 (72952897137226) true = box11987_10_gram10_right := by decide +kernel

private def box11987_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram10_left.bind (run row11987Orientation.signs 2 0x40718470))).map Grid.toRows)
private def box11987_10_gram11_run0 : Option (Grid 12) := box11987_10_gram11_run0Rows.map Grid.ofRows
private theorem box11987_10_gram11_run0_eq : (box11987_10_gram10_left.bind (run row11987Orientation.signs 2 0x40718470)) = box11987_10_gram11_run0 := by decide +kernel

private theorem box11987_10_gram11_run : box11987_10_gram10_left.bind (run row11987Orientation.signs 2 0x40718470) = box11987_10_gram11_run0 :=
  box11987_10_gram11_run0_eq

private def box11987_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram11_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11987_10_gram11_left : Option (Grid 12) := box11987_10_gram11_leftRows.map Grid.ofRows
private theorem box11987_10_gram11_left_eq : splitChild? row11987Orientation.signs box11987_10_gram11_run0 0 0 0 5 (91244018958479) false = box11987_10_gram11_left := by decide +kernel

private def box11987_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram11_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11987_10_gram11_right : Option (Grid 12) := box11987_10_gram11_rightRows.map Grid.ofRows
private theorem box11987_10_gram11_right_eq : splitChild? row11987Orientation.signs box11987_10_gram11_run0 0 0 0 5 (91244018958479) true = box11987_10_gram11_right := by decide +kernel

private def box11987_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_10_gram12_run0 : Option (Grid 12) := box11987_10_gram12_run0Rows.map Grid.ofRows
private theorem box11987_10_gram12_run0_eq : (box11987_10_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_10_gram12_run0 := by decide +kernel

private theorem box11987_10_gram12_run : box11987_10_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_10_gram12_run0 :=
  box11987_10_gram12_run0_eq

def box11987_10_gram12 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_10_gram12_checked : box11987_10_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram12_run (by decide +kernel)

private def box11987_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram11_right.bind (run row11987Orientation.signs 19 0x743043104075705440715470745054ba70b5b075b05454a0b450a0b5b0a5a075a085b0545480))).map Grid.toRows)
private def box11987_10_gram13_run0 : Option (Grid 12) := box11987_10_gram13_run0Rows.map Grid.ofRows
private theorem box11987_10_gram13_run0_eq : (box11987_10_gram11_right.bind (run row11987Orientation.signs 19 0x743043104075705440715470745054ba70b5b075b05454a0b450a0b5b0a5a075a085b0545480)) = box11987_10_gram13_run0 := by decide +kernel

private theorem box11987_10_gram13_run : box11987_10_gram11_right.bind (run row11987Orientation.signs 19 0x743043104075705440715470745054ba70b5b075b05454a0b450a0b5b0a5a075a085b0545480) = box11987_10_gram13_run0 :=
  box11987_10_gram13_run0_eq

def box11987_10_gram13 : Tree 12 := .close 19 0x743043104075705440715470745054ba70b5b075b05454a0b450a0b5b0a5a075a085b0545480
private theorem box11987_10_gram13_checked : box11987_10_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram13_run (by decide +kernel)

def box11987_10_gram11 : Tree 12 := .split 2 0x40718470 0 5 (91244018958479) box11987_10_gram12 box11987_10_gram13
private theorem box11987_10_gram11_checked : box11987_10_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram11_run box11987_10_gram11_left_eq box11987_10_gram11_right_eq box11987_10_gram12_checked box11987_10_gram13_checked

private def box11987_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram10_right.bind (run row11987Orientation.signs 4 0x4210213060723270))).map Grid.toRows)
private def box11987_10_gram14_run0 : Option (Grid 12) := box11987_10_gram14_run0Rows.map Grid.ofRows
private theorem box11987_10_gram14_run0_eq : (box11987_10_gram10_right.bind (run row11987Orientation.signs 4 0x4210213060723270)) = box11987_10_gram14_run0 := by decide +kernel

private theorem box11987_10_gram14_run : box11987_10_gram10_right.bind (run row11987Orientation.signs 4 0x4210213060723270) = box11987_10_gram14_run0 :=
  box11987_10_gram14_run0_eq

private def box11987_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram14_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11987_10_gram14_left : Option (Grid 12) := box11987_10_gram14_leftRows.map Grid.ofRows
private theorem box11987_10_gram14_left_eq : splitChild? row11987Orientation.signs box11987_10_gram14_run0 0 0 0 5 (91244018958479) false = box11987_10_gram14_left := by decide +kernel

private def box11987_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram14_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11987_10_gram14_right : Option (Grid 12) := box11987_10_gram14_rightRows.map Grid.ofRows
private theorem box11987_10_gram14_right_eq : splitChild? row11987Orientation.signs box11987_10_gram14_run0 0 0 0 5 (91244018958479) true = box11987_10_gram14_right := by decide +kernel

private theorem box11987_10_gram15_run : box11987_10_gram14_left.bind (run row11987Orientation.signs 0 0x0) = box11987_10_gram14_left :=
  run_from_zero row11987Orientation.signs 0 box11987_10_gram14_left

private def box11987_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram14_left 0 0 0 7 (95130255505668) false).map Grid.toRows)
private def box11987_10_gram15_left : Option (Grid 12) := box11987_10_gram15_leftRows.map Grid.ofRows
private theorem box11987_10_gram15_left_eq : splitChild? row11987Orientation.signs box11987_10_gram14_left 0 0 0 7 (95130255505668) false = box11987_10_gram15_left := by decide +kernel

private def box11987_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram14_left 0 0 0 7 (95130255505668) true).map Grid.toRows)
private def box11987_10_gram15_right : Option (Grid 12) := box11987_10_gram15_rightRows.map Grid.ofRows
private theorem box11987_10_gram15_right_eq : splitChild? row11987Orientation.signs box11987_10_gram14_left 0 0 0 7 (95130255505668) true = box11987_10_gram15_right := by decide +kernel

private def box11987_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram15_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130))).map Grid.toRows)
private def box11987_10_gram16_run0 : Option (Grid 12) := box11987_10_gram16_run0Rows.map Grid.ofRows
private theorem box11987_10_gram16_run0_eq : (box11987_10_gram15_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130)) = box11987_10_gram16_run0 := by decide +kernel

private theorem box11987_10_gram16_run : box11987_10_gram15_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130) = box11987_10_gram16_run0 :=
  box11987_10_gram16_run0_eq

def box11987_10_gram16 : Tree 12 := .close 5 0x54a05470a07540717130
private theorem box11987_10_gram16_checked : box11987_10_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram16_run (by decide +kernel)

private def box11987_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130))).map Grid.toRows)
private def box11987_10_gram17_run0 : Option (Grid 12) := box11987_10_gram17_run0Rows.map Grid.ofRows
private theorem box11987_10_gram17_run0_eq : (box11987_10_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130)) = box11987_10_gram17_run0 := by decide +kernel

private theorem box11987_10_gram17_run : box11987_10_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130) = box11987_10_gram17_run0 :=
  box11987_10_gram17_run0_eq

private def box11987_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram17_run0 0 0 0 5 (80104302276107) false).map Grid.toRows)
private def box11987_10_gram17_left : Option (Grid 12) := box11987_10_gram17_leftRows.map Grid.ofRows
private theorem box11987_10_gram17_left_eq : splitChild? row11987Orientation.signs box11987_10_gram17_run0 0 0 0 5 (80104302276107) false = box11987_10_gram17_left := by decide +kernel

private def box11987_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram17_run0 0 0 0 5 (80104302276107) true).map Grid.toRows)
private def box11987_10_gram17_right : Option (Grid 12) := box11987_10_gram17_rightRows.map Grid.ofRows
private theorem box11987_10_gram17_right_eq : splitChild? row11987Orientation.signs box11987_10_gram17_run0 0 0 0 5 (80104302276107) true = box11987_10_gram17_right := by decide +kernel

private def box11987_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram17_left.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850b4507450b25082504250215021303210b27687b5a0b5b0755174b05482a376b254a0b850b450b250a250215021303210b276b0a5a0755174b05454a0b4502150))).map Grid.toRows)
private def box11987_10_gram18_run0 : Option (Grid 12) := box11987_10_gram18_run0Rows.map Grid.ofRows
private theorem box11987_10_gram18_run0_eq : (box11987_10_gram17_left.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850b4507450b25082504250215021303210b27687b5a0b5b0755174b05482a376b254a0b850b450b250a250215021303210b276b0a5a0755174b05454a0b4502150)) = box11987_10_gram18_run0 := by decide +kernel

private def box11987_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram18_run0.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850))).map Grid.toRows)
private def box11987_10_gram18_run32 : Option (Grid 12) := box11987_10_gram18_run32Rows.map Grid.ofRows
private theorem box11987_10_gram18_run32_eq : (box11987_10_gram18_run0.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850)) = box11987_10_gram18_run32 := by decide +kernel

private def box11987_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram18_run32.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b572858475))).map Grid.toRows)
private def box11987_10_gram18_run64 : Option (Grid 12) := box11987_10_gram18_run64Rows.map Grid.ofRows
private theorem box11987_10_gram18_run64_eq : (box11987_10_gram18_run32.bind (run row11987Orientation.signs 32 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b572858475)) = box11987_10_gram18_run64 := by decide +kernel

private def box11987_10_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram18_run64.bind (run row11987Orientation.signs 23 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5))).map Grid.toRows)
private def box11987_10_gram18_run96 : Option (Grid 12) := box11987_10_gram18_run96Rows.map Grid.ofRows
private theorem box11987_10_gram18_run96_eq : (box11987_10_gram18_run64.bind (run row11987Orientation.signs 23 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5)) = box11987_10_gram18_run96 := by decide +kernel

private theorem box11987_10_gram18_run : box11987_10_gram17_left.bind (run row11987Orientation.signs 119 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850b4507450b25082504250215021303210b27687b5a0b5b0755174b05482a376b254a0b850b450b250a250215021303210b276b0a5a0755174b05454a0b4502150) = box11987_10_gram18_run96 :=
  run_from_eq row11987Orientation.signs 32 87 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850b4507450b25082504250215021303210b27687b5a0b5b0755174b05482a376b254a0b850b450b250a250215021303210b276b0a5a0755174b05454a0b4502150 box11987_10_gram18_run0_eq (run_from_eq row11987Orientation.signs 32 55 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850 box11987_10_gram18_run32_eq (run_from_eq row11987Orientation.signs 32 23 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b572858475 box11987_10_gram18_run64_eq (box11987_10_gram18_run96_eq)))

def box11987_10_gram18 : Tree 12 := .close 119 0x80b6b086608586948073658264728652605276b165b1427184a08250b150713021305120321074ba42b6b27687b5a0b572858475869461745174b154b054705480736472617276b14271407154a0b850b450b2508250b15021507130213061205120321074ba87b5a0b5728584755174b154b0547054807360b261726072407154a0b850b450b25082502150213064205120321074bab27687b5a0b572855174b054807376b24271407154a0b850b4507450b25082504250215021303210b27687b5a0b5b0755174b05482a376b254a0b850b450b250a250215021303210b276b0a5a0755174b05454a0b4502150
private theorem box11987_10_gram18_checked : box11987_10_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram18_run (by decide +kernel)

private def box11987_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram17_right.bind (run row11987Orientation.signs 17 0x5120b276b2857285825082a354a0a25021303210b085a085b875a075807387502150))).map Grid.toRows)
private def box11987_10_gram19_run0 : Option (Grid 12) := box11987_10_gram19_run0Rows.map Grid.ofRows
private theorem box11987_10_gram19_run0_eq : (box11987_10_gram17_right.bind (run row11987Orientation.signs 17 0x5120b276b2857285825082a354a0a25021303210b085a085b875a075807387502150)) = box11987_10_gram19_run0 := by decide +kernel

private theorem box11987_10_gram19_run : box11987_10_gram17_right.bind (run row11987Orientation.signs 17 0x5120b276b2857285825082a354a0a25021303210b085a085b875a075807387502150) = box11987_10_gram19_run0 :=
  box11987_10_gram19_run0_eq

private def box11987_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram19_run0 0 0 0 7 (106218934689889) false).map Grid.toRows)
private def box11987_10_gram19_left : Option (Grid 12) := box11987_10_gram19_leftRows.map Grid.ofRows
private theorem box11987_10_gram19_left_eq : splitChild? row11987Orientation.signs box11987_10_gram19_run0 0 0 0 7 (106218934689889) false = box11987_10_gram19_left := by decide +kernel

private def box11987_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram19_run0 0 0 0 7 (106218934689889) true).map Grid.toRows)
private def box11987_10_gram19_right : Option (Grid 12) := box11987_10_gram19_rightRows.map Grid.ofRows
private theorem box11987_10_gram19_right_eq : splitChild? row11987Orientation.signs box11987_10_gram19_run0 0 0 0 7 (106218934689889) true = box11987_10_gram19_right := by decide +kernel

private def box11987_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram19_left.bind (run row11987Orientation.signs 32 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7b276b0755174b154b05476b2617254714071b451745154a0b1705170b250b15021505120b276b0a5b175a0755174b154b05476b260724071b470217072507130))).map Grid.toRows)
private def box11987_10_gram20_run0 : Option (Grid 12) := box11987_10_gram20_run0Rows.map Grid.ofRows
private theorem box11987_10_gram20_run0_eq : (box11987_10_gram19_left.bind (run row11987Orientation.signs 32 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7b276b0755174b154b05476b2617254714071b451745154a0b1705170b250b15021505120b276b0a5b175a0755174b154b05476b260724071b470217072507130)) = box11987_10_gram20_run0 := by decide +kernel

private def box11987_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram20_run0.bind (run row11987Orientation.signs 26 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7))).map Grid.toRows)
private def box11987_10_gram20_run32 : Option (Grid 12) := box11987_10_gram20_run32Rows.map Grid.ofRows
private theorem box11987_10_gram20_run32_eq : (box11987_10_gram20_run0.bind (run row11987Orientation.signs 26 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7)) = box11987_10_gram20_run32 := by decide +kernel

private theorem box11987_10_gram20_run : box11987_10_gram19_left.bind (run row11987Orientation.signs 58 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7b276b0755174b154b05476b2617254714071b451745154a0b1705170b250b15021505120b276b0a5b175a0755174b154b05476b260724071b470217072507130) = box11987_10_gram20_run32 :=
  run_from_eq row11987Orientation.signs 32 26 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7b276b0755174b154b05476b2617254714071b451745154a0b1705170b250b15021505120b276b0a5b175a0755174b154b05476b260724071b470217072507130 box11987_10_gram20_run0_eq (box11987_10_gram20_run32_eq)

def box11987_10_gram20 : Tree 12 := .close 58 0xb62060b8b086b276869460748073875360b2647276b14271b251405186b084a054a0b850845074504250b150215061205310a0b7b276b0755174b154b05476b2617254714071b451745154a0b1705170b250b15021505120b276b0a5b175a0755174b154b05476b260724071b470217072507130
private theorem box11987_10_gram20_checked : box11987_10_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram20_run (by decide +kernel)

private def box11987_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram19_right.bind (run row11987Orientation.signs 32 0x429892b6b9859243427184a09580938490849041403143708450b2859184403184a04370845082504250815021304310321095a8a0b7b875a875b07551748073217087507130))).map Grid.toRows)
private def box11987_10_gram21_run0 : Option (Grid 12) := box11987_10_gram21_run0Rows.map Grid.ofRows
private theorem box11987_10_gram21_run0_eq : (box11987_10_gram19_right.bind (run row11987Orientation.signs 32 0x429892b6b9859243427184a09580938490849041403143708450b2859184403184a04370845082504250815021304310321095a8a0b7b875a875b07551748073217087507130)) = box11987_10_gram21_run0 := by decide +kernel

private def box11987_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram21_run0.bind (run row11987Orientation.signs 3 0x429892b6b985))).map Grid.toRows)
private def box11987_10_gram21_run32 : Option (Grid 12) := box11987_10_gram21_run32Rows.map Grid.ofRows
private theorem box11987_10_gram21_run32_eq : (box11987_10_gram21_run0.bind (run row11987Orientation.signs 3 0x429892b6b985)) = box11987_10_gram21_run32 := by decide +kernel

private theorem box11987_10_gram21_run : box11987_10_gram19_right.bind (run row11987Orientation.signs 35 0x429892b6b9859243427184a09580938490849041403143708450b2859184403184a04370845082504250815021304310321095a8a0b7b875a875b07551748073217087507130) = box11987_10_gram21_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0x429892b6b9859243427184a09580938490849041403143708450b2859184403184a04370845082504250815021304310321095a8a0b7b875a875b07551748073217087507130 box11987_10_gram21_run0_eq (box11987_10_gram21_run32_eq)

def box11987_10_gram21 : Tree 12 := .close 35 0x429892b6b9859243427184a09580938490849041403143708450b2859184403184a04370845082504250815021304310321095a8a0b7b875a875b07551748073217087507130
private theorem box11987_10_gram21_checked : box11987_10_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram21_run (by decide +kernel)

def box11987_10_gram19 : Tree 12 := .split 17 0x5120b276b2857285825082a354a0a25021303210b085a085b875a075807387502150 0 7 (106218934689889) box11987_10_gram20 box11987_10_gram21
private theorem box11987_10_gram19_checked : box11987_10_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram19_run box11987_10_gram19_left_eq box11987_10_gram19_right_eq box11987_10_gram20_checked box11987_10_gram21_checked

def box11987_10_gram17 : Tree 12 := .split 7 0x517454a0a0744071517087507130 0 5 (80104302276107) box11987_10_gram18 box11987_10_gram19
private theorem box11987_10_gram17_checked : box11987_10_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram17_run box11987_10_gram17_left_eq box11987_10_gram17_right_eq box11987_10_gram18_checked box11987_10_gram19_checked

def box11987_10_gram15 : Tree 12 := .split 0 0x0 0 7 (95130255505668) box11987_10_gram16 box11987_10_gram17
private theorem box11987_10_gram15_checked : box11987_10_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram15_run box11987_10_gram15_left_eq box11987_10_gram15_right_eq box11987_10_gram16_checked box11987_10_gram17_checked

private def box11987_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750))).map Grid.toRows)
private def box11987_10_gram22_run0 : Option (Grid 12) := box11987_10_gram22_run0Rows.map Grid.ofRows
private theorem box11987_10_gram22_run0_eq : (box11987_10_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750)) = box11987_10_gram22_run0 := by decide +kernel

private theorem box11987_10_gram22_run : box11987_10_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750) = box11987_10_gram22_run0 :=
  box11987_10_gram22_run0_eq

private def box11987_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram22_run0 0 0 0 7 (95130255505668) false).map Grid.toRows)
private def box11987_10_gram22_left : Option (Grid 12) := box11987_10_gram22_leftRows.map Grid.ofRows
private theorem box11987_10_gram22_left_eq : splitChild? row11987Orientation.signs box11987_10_gram22_run0 0 0 0 7 (95130255505668) false = box11987_10_gram22_left := by decide +kernel

private def box11987_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram22_run0 0 0 0 7 (95130255505668) true).map Grid.toRows)
private def box11987_10_gram22_right : Option (Grid 12) := box11987_10_gram22_rightRows.map Grid.ofRows
private theorem box11987_10_gram22_right_eq : splitChild? row11987Orientation.signs box11987_10_gram22_run0 0 0 0 7 (95130255505668) true = box11987_10_gram22_right := by decide +kernel

private def box11987_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram22_left.bind (run row11987Orientation.signs 7 0x847043704310a074407151707130))).map Grid.toRows)
private def box11987_10_gram23_run0 : Option (Grid 12) := box11987_10_gram23_run0Rows.map Grid.ofRows
private theorem box11987_10_gram23_run0_eq : (box11987_10_gram22_left.bind (run row11987Orientation.signs 7 0x847043704310a074407151707130)) = box11987_10_gram23_run0 := by decide +kernel

private theorem box11987_10_gram23_run : box11987_10_gram22_left.bind (run row11987Orientation.signs 7 0x847043704310a074407151707130) = box11987_10_gram23_run0 :=
  box11987_10_gram23_run0_eq

private def box11987_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram23_run0 0 0 0 5 (102383735640850) false).map Grid.toRows)
private def box11987_10_gram23_left : Option (Grid 12) := box11987_10_gram23_leftRows.map Grid.ofRows
private theorem box11987_10_gram23_left_eq : splitChild? row11987Orientation.signs box11987_10_gram23_run0 0 0 0 5 (102383735640850) false = box11987_10_gram23_left := by decide +kernel

private def box11987_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram23_run0 0 0 0 5 (102383735640850) true).map Grid.toRows)
private def box11987_10_gram23_right : Option (Grid 12) := box11987_10_gram23_rightRows.map Grid.ofRows
private theorem box11987_10_gram23_right_eq : splitChild? row11987Orientation.signs box11987_10_gram23_run0 0 0 0 5 (102383735640850) true = box11987_10_gram23_right := by decide +kernel

private def box11987_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram23_left.bind (run row11987Orientation.signs 32 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b064705470b4507450b2507130b27687b5b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506120b276a0b5b0a5a075b05454a0))).map Grid.toRows)
private def box11987_10_gram24_run0 : Option (Grid 12) := box11987_10_gram24_run0Rows.map Grid.ofRows
private theorem box11987_10_gram24_run0_eq : (box11987_10_gram23_left.bind (run row11987Orientation.signs 32 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b064705470b4507450b2507130b27687b5b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506120b276a0b5b0a5a075b05454a0)) = box11987_10_gram24_run0 := by decide +kernel

private def box11987_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram24_run0.bind (run row11987Orientation.signs 26 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b0))).map Grid.toRows)
private def box11987_10_gram24_run32 : Option (Grid 12) := box11987_10_gram24_run32Rows.map Grid.ofRows
private theorem box11987_10_gram24_run32_eq : (box11987_10_gram24_run0.bind (run row11987Orientation.signs 26 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b0)) = box11987_10_gram24_run32 := by decide +kernel

private theorem box11987_10_gram24_run : box11987_10_gram23_left.bind (run row11987Orientation.signs 58 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b064705470b4507450b2507130b27687b5b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506120b276a0b5b0a5a075b05454a0) = box11987_10_gram24_run32 :=
  run_from_eq row11987Orientation.signs 32 26 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b064705470b4507450b2507130b27687b5b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506120b276a0b5b0a5a075b05454a0 box11987_10_gram24_run0_eq (box11987_10_gram24_run32_eq)

def box11987_10_gram24 : Tree 12 := .close 58 0x7641617076407130649884758694705460b286b076b064705470b85084507450b250b27684756074b0547054807360b2407176b064705470b4507450b2507130b27687b5b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506120b276a0b5b0a5a075b05454a0
private theorem box11987_10_gram24_checked : box11987_10_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram24_run (by decide +kernel)

private def box11987_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram23_right.bind (run row11987Orientation.signs 32 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b790a4b054a980b45054baa0b790a4b0544271a9802170b450425054ba728590a49384b4508450825095a853a882a5b085a085b875a875b054807354808750a250))).map Grid.toRows)
private def box11987_10_gram25_run0 : Option (Grid 12) := box11987_10_gram25_run0Rows.map Grid.ofRows
private theorem box11987_10_gram25_run0_eq : (box11987_10_gram23_right.bind (run row11987Orientation.signs 32 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b790a4b054a980b45054baa0b790a4b0544271a9802170b450425054ba728590a49384b4508450825095a853a882a5b085a085b875a875b054807354808750a250)) = box11987_10_gram25_run0 := by decide +kernel

private def box11987_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram25_run0.bind (run row11987Orientation.signs 32 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b7))).map Grid.toRows)
private def box11987_10_gram25_run32 : Option (Grid 12) := box11987_10_gram25_run32Rows.map Grid.ofRows
private theorem box11987_10_gram25_run32_eq : (box11987_10_gram25_run0.bind (run row11987Orientation.signs 32 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b7)) = box11987_10_gram25_run32 := by decide +kernel

private theorem box11987_10_gram25_run : box11987_10_gram23_right.bind (run row11987Orientation.signs 64 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b790a4b054a980b45054baa0b790a4b0544271a9802170b450425054ba728590a49384b4508450825095a853a882a5b085a085b875a875b054807354808750a250) = box11987_10_gram25_run32 :=
  run_from_eq row11987Orientation.signs 32 32 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b790a4b054a980b45054baa0b790a4b0544271a9802170b450425054ba728590a49384b4508450825095a853a882a5b085a085b875a875b054807354808750a250 box11987_10_gram25_run0_eq (box11987_10_gram25_run32_eq)

private def box11987_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram25_run32 0 0 0 7 (84041576321447) false).map Grid.toRows)
private def box11987_10_gram25_left : Option (Grid 12) := box11987_10_gram25_leftRows.map Grid.ofRows
private theorem box11987_10_gram25_left_eq : splitChild? row11987Orientation.signs box11987_10_gram25_run32 0 0 0 7 (84041576321447) false = box11987_10_gram25_left := by decide +kernel

private def box11987_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram25_run32 0 0 0 7 (84041576321447) true).map Grid.toRows)
private def box11987_10_gram25_right : Option (Grid 12) := box11987_10_gram25_rightRows.map Grid.ofRows
private theorem box11987_10_gram25_right_eq : splitChild? row11987Orientation.signs box11987_10_gram25_run32 0 0 0 7 (84041576321447) true = box11987_10_gram25_right := by decide +kernel

private def box11987_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram25_left.bind (run row11987Orientation.signs 17 0xa185a194819491745174a98397839183934242718470437032708170217072507130))).map Grid.toRows)
private def box11987_10_gram26_run0 : Option (Grid 12) := box11987_10_gram26_run0Rows.map Grid.ofRows
private theorem box11987_10_gram26_run0_eq : (box11987_10_gram25_left.bind (run row11987Orientation.signs 17 0xa185a194819491745174a98397839183934242718470437032708170217072507130)) = box11987_10_gram26_run0 := by decide +kernel

private theorem box11987_10_gram26_run : box11987_10_gram25_left.bind (run row11987Orientation.signs 17 0xa185a194819491745174a98397839183934242718470437032708170217072507130) = box11987_10_gram26_run0 :=
  box11987_10_gram26_run0_eq

def box11987_10_gram26 : Tree 12 := .close 17 0xa185a194819491745174a98397839183934242718470437032708170217072507130
private theorem box11987_10_gram26_checked : box11987_10_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram26_run (by decide +kernel)

private def box11987_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram25_right.bind (run row11987Orientation.signs 21 0x219792b6b985b285b87591a4a194a983978395839243a172934242719741934143703270217087507130))).map Grid.toRows)
private def box11987_10_gram27_run0 : Option (Grid 12) := box11987_10_gram27_run0Rows.map Grid.ofRows
private theorem box11987_10_gram27_run0_eq : (box11987_10_gram25_right.bind (run row11987Orientation.signs 21 0x219792b6b985b285b87591a4a194a983978395839243a172934242719741934143703270217087507130)) = box11987_10_gram27_run0 := by decide +kernel

private theorem box11987_10_gram27_run : box11987_10_gram25_right.bind (run row11987Orientation.signs 21 0x219792b6b985b285b87591a4a194a983978395839243a172934242719741934143703270217087507130) = box11987_10_gram27_run0 :=
  box11987_10_gram27_run0_eq

def box11987_10_gram27 : Tree 12 := .close 21 0x219792b6b985b285b87591a4a194a983978395839243a172934242719741934143703270217087507130
private theorem box11987_10_gram27_checked : box11987_10_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram27_run (by decide +kernel)

def box11987_10_gram25 : Tree 12 := .split 64 0x429892b691729741b98591729742b85097409052a3b7b2a792b6b98597859285b375b0549580b850a250531054baa0b7b2a790845174b054b450a25054baa0b790a4b054a980b45054baa0b790a4b0544271a9802170b450425054ba728590a49384b4508450825095a853a882a5b085a085b875a875b054807354808750a250 0 7 (84041576321447) box11987_10_gram26 box11987_10_gram27
private theorem box11987_10_gram25_checked : box11987_10_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram25_run box11987_10_gram25_left_eq box11987_10_gram25_right_eq box11987_10_gram26_checked box11987_10_gram27_checked

def box11987_10_gram23 : Tree 12 := .split 7 0x847043704310a074407151707130 0 5 (102383735640850) box11987_10_gram24 box11987_10_gram25
private theorem box11987_10_gram23_checked : box11987_10_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram23_run box11987_10_gram23_left_eq box11987_10_gram23_right_eq box11987_10_gram24_checked box11987_10_gram25_checked

private def box11987_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram22_right.bind (run row11987Orientation.signs 19 0x54a04370431053a8b875a0758273807363726172607242714071327051702170875072307130))).map Grid.toRows)
private def box11987_10_gram28_run0 : Option (Grid 12) := box11987_10_gram28_run0Rows.map Grid.ofRows
private theorem box11987_10_gram28_run0_eq : (box11987_10_gram22_right.bind (run row11987Orientation.signs 19 0x54a04370431053a8b875a0758273807363726172607242714071327051702170875072307130)) = box11987_10_gram28_run0 := by decide +kernel

private theorem box11987_10_gram28_run : box11987_10_gram22_right.bind (run row11987Orientation.signs 19 0x54a04370431053a8b875a0758273807363726172607242714071327051702170875072307130) = box11987_10_gram28_run0 :=
  box11987_10_gram28_run0_eq

private def box11987_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram28_run0 0 0 0 5 (102383735640850) false).map Grid.toRows)
private def box11987_10_gram28_left : Option (Grid 12) := box11987_10_gram28_leftRows.map Grid.ofRows
private theorem box11987_10_gram28_left_eq : splitChild? row11987Orientation.signs box11987_10_gram28_run0 0 0 0 5 (102383735640850) false = box11987_10_gram28_left := by decide +kernel

private def box11987_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram28_run0 0 0 0 5 (102383735640850) true).map Grid.toRows)
private def box11987_10_gram28_right : Option (Grid 12) := box11987_10_gram28_rightRows.map Grid.ofRows
private theorem box11987_10_gram28_right_eq : splitChild? row11987Orientation.signs box11987_10_gram28_run0 0 0 0 5 (102383735640850) true = box11987_10_gram28_right := by decide +kernel

private def box11987_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram28_left.bind (run row11987Orientation.signs 20 0xb27676b2b276b15476b2b450425021306120b276938476b284a03270b2857285b075a07584508250))).map Grid.toRows)
private def box11987_10_gram29_run0 : Option (Grid 12) := box11987_10_gram29_run0Rows.map Grid.ofRows
private theorem box11987_10_gram29_run0_eq : (box11987_10_gram28_left.bind (run row11987Orientation.signs 20 0xb27676b2b276b15476b2b450425021306120b276938476b284a03270b2857285b075a07584508250)) = box11987_10_gram29_run0 := by decide +kernel

private theorem box11987_10_gram29_run : box11987_10_gram28_left.bind (run row11987Orientation.signs 20 0xb27676b2b276b15476b2b450425021306120b276938476b284a03270b2857285b075a07584508250) = box11987_10_gram29_run0 :=
  box11987_10_gram29_run0_eq

private def box11987_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram29_run0 0 0 0 7 (106218934689889) false).map Grid.toRows)
private def box11987_10_gram29_left : Option (Grid 12) := box11987_10_gram29_leftRows.map Grid.ofRows
private theorem box11987_10_gram29_left_eq : splitChild? row11987Orientation.signs box11987_10_gram29_run0 0 0 0 7 (106218934689889) false = box11987_10_gram29_left := by decide +kernel

private def box11987_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_10_gram29_run0 0 0 0 7 (106218934689889) true).map Grid.toRows)
private def box11987_10_gram29_right : Option (Grid 12) := box11987_10_gram29_rightRows.map Grid.ofRows
private theorem box11987_10_gram29_right_eq : splitChild? row11987Orientation.signs box11987_10_gram29_run0 0 0 0 7 (106218934689889) true = box11987_10_gram29_right := by decide +kernel

private def box11987_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram29_left.bind (run row11987Orientation.signs 18 0x429892b6b98592434271958032702170b2859384908484a043708450825090a480734071))).map Grid.toRows)
private def box11987_10_gram30_run0 : Option (Grid 12) := box11987_10_gram30_run0Rows.map Grid.ofRows
private theorem box11987_10_gram30_run0_eq : (box11987_10_gram29_left.bind (run row11987Orientation.signs 18 0x429892b6b98592434271958032702170b2859384908484a043708450825090a480734071)) = box11987_10_gram30_run0 := by decide +kernel

private theorem box11987_10_gram30_run : box11987_10_gram29_left.bind (run row11987Orientation.signs 18 0x429892b6b98592434271958032702170b2859384908484a043708450825090a480734071) = box11987_10_gram30_run0 :=
  box11987_10_gram30_run0_eq

def box11987_10_gram30 : Tree 12 := .close 18 0x429892b6b98592434271958032702170b2859384908484a043708450825090a480734071
private theorem box11987_10_gram30_checked : box11987_10_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11987_10_gram30_run (by decide +kernel)

private def box11987_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram29_right.bind (run row11987Orientation.signs 32 0x80949062605265b160719041403184a04370b170431051b7a0b792b6b285b875b07561748073924376b26472617242714031647043703270b1702170875072307130))).map Grid.toRows)
private def box11987_10_gram31_run0 : Option (Grid 12) := box11987_10_gram31_run0Rows.map Grid.ofRows
private theorem box11987_10_gram31_run0_eq : (box11987_10_gram29_right.bind (run row11987Orientation.signs 32 0x80949062605265b160719041403184a04370b170431051b7a0b792b6b285b875b07561748073924376b26472617242714031647043703270b1702170875072307130)) = box11987_10_gram31_run0 := by decide +kernel

private def box11987_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram31_run0.bind (run row11987Orientation.signs 1 0x8094))).map Grid.toRows)
private def box11987_10_gram31_run32 : Option (Grid 12) := box11987_10_gram31_run32Rows.map Grid.ofRows
private theorem box11987_10_gram31_run32_eq : (box11987_10_gram31_run0.bind (run row11987Orientation.signs 1 0x8094)) = box11987_10_gram31_run32 := by decide +kernel

private theorem box11987_10_gram31_run : box11987_10_gram29_right.bind (run row11987Orientation.signs 33 0x80949062605265b160719041403184a04370b170431051b7a0b792b6b285b875b07561748073924376b26472617242714031647043703270b1702170875072307130) = box11987_10_gram31_run32 :=
  run_from_eq row11987Orientation.signs 32 1 0x80949062605265b160719041403184a04370b170431051b7a0b792b6b285b875b07561748073924376b26472617242714031647043703270b1702170875072307130 box11987_10_gram31_run0_eq (box11987_10_gram31_run32_eq)

def box11987_10_gram31 : Tree 12 := .close 33 0x80949062605265b160719041403184a04370b170431051b7a0b792b6b285b875b07561748073924376b26472617242714031647043703270b1702170875072307130
private theorem box11987_10_gram31_checked : box11987_10_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram31_run (by decide +kernel)

def box11987_10_gram29 : Tree 12 := .split 20 0xb27676b2b276b15476b2b450425021306120b276938476b284a03270b2857285b075a07584508250 0 7 (106218934689889) box11987_10_gram30 box11987_10_gram31
private theorem box11987_10_gram29_checked : box11987_10_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram29_run box11987_10_gram29_left_eq box11987_10_gram29_right_eq box11987_10_gram30_checked box11987_10_gram31_checked

private def box11987_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram28_right.bind (run row11987Orientation.signs 32 0xb286b276869486b276b26472643276b1427186b076b063b084a0b3703270b17082502150b1307130513064206120b3a853a872b670a5b285b085a085b875a875b075a0758073605287508250425021505130))).map Grid.toRows)
private def box11987_10_gram32_run0 : Option (Grid 12) := box11987_10_gram32_run0Rows.map Grid.ofRows
private theorem box11987_10_gram32_run0_eq : (box11987_10_gram28_right.bind (run row11987Orientation.signs 32 0xb286b276869486b276b26472643276b1427186b076b063b084a0b3703270b17082502150b1307130513064206120b3a853a872b670a5b285b085a085b875a875b075a0758073605287508250425021505130)) = box11987_10_gram32_run0 := by decide +kernel

private def box11987_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram32_run0.bind (run row11987Orientation.signs 9 0xb286b276869486b276b26472643276b14271))).map Grid.toRows)
private def box11987_10_gram32_run32 : Option (Grid 12) := box11987_10_gram32_run32Rows.map Grid.ofRows
private theorem box11987_10_gram32_run32_eq : (box11987_10_gram32_run0.bind (run row11987Orientation.signs 9 0xb286b276869486b276b26472643276b14271)) = box11987_10_gram32_run32 := by decide +kernel

private theorem box11987_10_gram32_run : box11987_10_gram28_right.bind (run row11987Orientation.signs 41 0xb286b276869486b276b26472643276b1427186b076b063b084a0b3703270b17082502150b1307130513064206120b3a853a872b670a5b285b085a085b875a875b075a0758073605287508250425021505130) = box11987_10_gram32_run32 :=
  run_from_eq row11987Orientation.signs 32 9 0xb286b276869486b276b26472643276b1427186b076b063b084a0b3703270b17082502150b1307130513064206120b3a853a872b670a5b285b085a085b875a875b075a0758073605287508250425021505130 box11987_10_gram32_run0_eq (box11987_10_gram32_run32_eq)

def box11987_10_gram32 : Tree 12 := .close 41 0xb286b276869486b276b26472643276b1427186b076b063b084a0b3703270b17082502150b1307130513064206120b3a853a872b670a5b285b085a085b875a875b075a0758073605287508250425021505130
private theorem box11987_10_gram32_checked : box11987_10_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram32_run (by decide +kernel)

def box11987_10_gram28 : Tree 12 := .split 19 0x54a04370431053a8b875a0758273807363726172607242714071327051702170875072307130 0 5 (102383735640850) box11987_10_gram29 box11987_10_gram32
private theorem box11987_10_gram28_checked : box11987_10_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram28_run box11987_10_gram28_left_eq box11987_10_gram28_right_eq box11987_10_gram29_checked box11987_10_gram32_checked

def box11987_10_gram22 : Tree 12 := .split 3 0xb085a0858750 0 7 (95130255505668) box11987_10_gram23 box11987_10_gram28
private theorem box11987_10_gram22_checked : box11987_10_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram22_run box11987_10_gram22_left_eq box11987_10_gram22_right_eq box11987_10_gram23_checked box11987_10_gram28_checked

def box11987_10_gram14 : Tree 12 := .split 4 0x4210213060723270 0 5 (91244018958479) box11987_10_gram15 box11987_10_gram22
private theorem box11987_10_gram14_checked : box11987_10_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram14_run box11987_10_gram14_left_eq box11987_10_gram14_right_eq box11987_10_gram15_checked box11987_10_gram22_checked

def box11987_10_gram10 : Tree 12 := .split 2 0xa085b075 0 7 (72952897137226) box11987_10_gram11 box11987_10_gram14
private theorem box11987_10_gram10_checked : box11987_10_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_10_gram10_run box11987_10_gram10_left_eq box11987_10_gram10_right_eq box11987_10_gram11_checked box11987_10_gram14_checked

def box11987_10_gram2 : Tree 12 := .split 1 0x4071 0 5 (68964585593736) box11987_10_gram3 box11987_10_gram10
private theorem box11987_10_gram2_checked : box11987_10_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram2_run box11987_10_gram2_left_eq box11987_10_gram2_right_eq box11987_10_gram3_checked box11987_10_gram10_checked

private def box11987_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram1_right.bind (run row11987Orientation.signs 32 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b4704370217071302130431042103210b276b17376b2b37270324071327021707130213070323210b27676b2217071302130b07270323270b275a27542756072703232707230))).map Grid.toRows)
private def box11987_10_gram33_run0 : Option (Grid 12) := box11987_10_gram33_run0Rows.map Grid.ofRows
private theorem box11987_10_gram33_run0_eq : (box11987_10_gram1_right.bind (run row11987Orientation.signs 32 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b4704370217071302130431042103210b276b17376b2b37270324071327021707130213070323210b27676b2217071302130b07270323270b275a27542756072703232707230)) = box11987_10_gram33_run0 := by decide +kernel

private def box11987_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram33_run0.bind (run row11987Orientation.signs 32 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b47043702170))).map Grid.toRows)
private def box11987_10_gram33_run32 : Option (Grid 12) := box11987_10_gram33_run32Rows.map Grid.ofRows
private theorem box11987_10_gram33_run32_eq : (box11987_10_gram33_run0.bind (run row11987Orientation.signs 32 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b47043702170)) = box11987_10_gram33_run32 := by decide +kernel

private def box11987_10_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_10_gram33_run32.bind (run row11987Orientation.signs 31 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172))).map Grid.toRows)
private def box11987_10_gram33_run64 : Option (Grid 12) := box11987_10_gram33_run64Rows.map Grid.ofRows
private theorem box11987_10_gram33_run64_eq : (box11987_10_gram33_run32.bind (run row11987Orientation.signs 31 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172)) = box11987_10_gram33_run64 := by decide +kernel

private theorem box11987_10_gram33_run : box11987_10_gram1_right.bind (run row11987Orientation.signs 95 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b4704370217071302130431042103210b276b17376b2b37270324071327021707130213070323210b27676b2217071302130b07270323270b275a27542756072703232707230) = box11987_10_gram33_run64 :=
  run_from_eq row11987Orientation.signs 32 63 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b4704370217071302130431042103210b276b17376b2b37270324071327021707130213070323210b27676b2217071302130b07270323270b275a27542756072703232707230 box11987_10_gram33_run0_eq (run_from_eq row11987Orientation.signs 32 31 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b47043702170 box11987_10_gram33_run32_eq (box11987_10_gram33_run64_eq))

def box11987_10_gram33 : Tree 12 := .close 95 0x64988496869486a36472a3726372a63276b1427184a07430713021304310421032108475a2746174a074b1548073b47264725472a3726372b17261725172a072a042703276b1427140314370217087507130213064206120431042103210a274b154b4725472b1726172517251425042b132703242714031b4704370217071302130431042103210b276b17376b2b37270324071327021707130213070323210b27676b2217071302130b07270323270b275a27542756072703232707230
private theorem box11987_10_gram33_checked : box11987_10_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11987_10_gram33_run (by decide +kernel)

def box11987_10_gram1 : Tree 12 := .split 0 0x0 0 7 (117307613874111) box11987_10_gram2 box11987_10_gram33
theorem box11987_10_gram1_checked : box11987_10_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_10_gram1_run box11987_10_gram1_left_eq box11987_10_gram1_right_eq box11987_10_gram2_checked box11987_10_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

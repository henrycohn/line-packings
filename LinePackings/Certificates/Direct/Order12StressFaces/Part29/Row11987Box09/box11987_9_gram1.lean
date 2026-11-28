module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box09.Bounds

/-! # Gram checks for row 11987 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_9_gram1_run : box11987_9_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_9_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_9_gram0_left

private def box11987_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram0_left 0 0 0 7 (117017257222908) false).map Grid.toRows)
private def box11987_9_gram1_left : Option (Grid 12) := box11987_9_gram1_leftRows.map Grid.ofRows
private theorem box11987_9_gram1_left_eq : splitChild? row11987Orientation.signs box11987_9_gram0_left 0 0 0 7 (117017257222908) false = box11987_9_gram1_left := by decide +kernel

private def box11987_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram0_left 0 0 0 7 (117017257222908) true).map Grid.toRows)
private def box11987_9_gram1_right : Option (Grid 12) := box11987_9_gram1_rightRows.map Grid.ofRows
private theorem box11987_9_gram1_right_eq : splitChild? row11987Orientation.signs box11987_9_gram0_left 0 0 0 7 (117017257222908) true = box11987_9_gram1_right := by decide +kernel

private def box11987_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_9_gram2_run0 : Option (Grid 12) := box11987_9_gram2_run0Rows.map Grid.ofRows
private theorem box11987_9_gram2_run0_eq : (box11987_9_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_9_gram2_run0 := by decide +kernel

private theorem box11987_9_gram2_run : box11987_9_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_9_gram2_run0 :=
  box11987_9_gram2_run0_eq

private def box11987_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram2_run0 0 0 0 5 (68367291040059) false).map Grid.toRows)
private def box11987_9_gram2_left : Option (Grid 12) := box11987_9_gram2_leftRows.map Grid.ofRows
private theorem box11987_9_gram2_left_eq : splitChild? row11987Orientation.signs box11987_9_gram2_run0 0 0 0 5 (68367291040059) false = box11987_9_gram2_left := by decide +kernel

private def box11987_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram2_run0 0 0 0 5 (68367291040059) true).map Grid.toRows)
private def box11987_9_gram2_right : Option (Grid 12) := box11987_9_gram2_rightRows.map Grid.ofRows
private theorem box11987_9_gram2_right_eq : splitChild? row11987Orientation.signs box11987_9_gram2_run0 0 0 0 5 (68367291040059) true = box11987_9_gram2_right := by decide +kernel

private def box11987_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram2_left.bind (run row11987Orientation.signs 1 0xb052))).map Grid.toRows)
private def box11987_9_gram3_run0 : Option (Grid 12) := box11987_9_gram3_run0Rows.map Grid.ofRows
private theorem box11987_9_gram3_run0_eq : (box11987_9_gram2_left.bind (run row11987Orientation.signs 1 0xb052)) = box11987_9_gram3_run0 := by decide +kernel

private theorem box11987_9_gram3_run : box11987_9_gram2_left.bind (run row11987Orientation.signs 1 0xb052) = box11987_9_gram3_run0 :=
  box11987_9_gram3_run0_eq

private def box11987_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram3_run0 0 0 0 7 (72296076587502) false).map Grid.toRows)
private def box11987_9_gram3_left : Option (Grid 12) := box11987_9_gram3_leftRows.map Grid.ofRows
private theorem box11987_9_gram3_left_eq : splitChild? row11987Orientation.signs box11987_9_gram3_run0 0 0 0 7 (72296076587502) false = box11987_9_gram3_left := by decide +kernel

private def box11987_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram3_run0 0 0 0 7 (72296076587502) true).map Grid.toRows)
private def box11987_9_gram3_right : Option (Grid 12) := box11987_9_gram3_rightRows.map Grid.ofRows
private theorem box11987_9_gram3_right_eq : splitChild? row11987Orientation.signs box11987_9_gram3_run0 0 0 0 7 (72296076587502) true = box11987_9_gram3_right := by decide +kernel

private def box11987_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_9_gram4_run0 : Option (Grid 12) := box11987_9_gram4_run0Rows.map Grid.ofRows
private theorem box11987_9_gram4_run0_eq : (box11987_9_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_9_gram4_run0 := by decide +kernel

private theorem box11987_9_gram4_run : box11987_9_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_9_gram4_run0 :=
  box11987_9_gram4_run0_eq

def box11987_9_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_9_gram4_checked : box11987_9_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram4_run (by decide +kernel)

private def box11987_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram3_right.bind (run row11987Orientation.signs 15 0x54baa0b7b054b45054bab45054ba54808470b450b0544071548084707130))).map Grid.toRows)
private def box11987_9_gram5_run0 : Option (Grid 12) := box11987_9_gram5_run0Rows.map Grid.ofRows
private theorem box11987_9_gram5_run0_eq : (box11987_9_gram3_right.bind (run row11987Orientation.signs 15 0x54baa0b7b054b45054bab45054ba54808470b450b0544071548084707130)) = box11987_9_gram5_run0 := by decide +kernel

private theorem box11987_9_gram5_run : box11987_9_gram3_right.bind (run row11987Orientation.signs 15 0x54baa0b7b054b45054bab45054ba54808470b450b0544071548084707130) = box11987_9_gram5_run0 :=
  box11987_9_gram5_run0_eq

private def box11987_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram5_run0 0 0 0 5 (45842348950986) false).map Grid.toRows)
private def box11987_9_gram5_left : Option (Grid 12) := box11987_9_gram5_leftRows.map Grid.ofRows
private theorem box11987_9_gram5_left_eq : splitChild? row11987Orientation.signs box11987_9_gram5_run0 0 0 0 5 (45842348950986) false = box11987_9_gram5_left := by decide +kernel

private def box11987_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram5_run0 0 0 0 5 (45842348950986) true).map Grid.toRows)
private def box11987_9_gram5_right : Option (Grid 12) := box11987_9_gram5_rightRows.map Grid.ofRows
private theorem box11987_9_gram5_right_eq : splitChild? row11987Orientation.signs box11987_9_gram5_run0 0 0 0 5 (45842348950986) true = box11987_9_gram5_right := by decide +kernel

private def box11987_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram5_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_9_gram6_run0 : Option (Grid 12) := box11987_9_gram6_run0Rows.map Grid.ofRows
private theorem box11987_9_gram6_run0_eq : (box11987_9_gram5_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_9_gram6_run0 := by decide +kernel

private theorem box11987_9_gram6_run : box11987_9_gram5_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_9_gram6_run0 :=
  box11987_9_gram6_run0_eq

def box11987_9_gram6 : Tree 12 := .close 1 0x7450
private theorem box11987_9_gram6_checked : box11987_9_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram6_run (by decide +kernel)

private def box11987_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram5_right.bind (run row11987Orientation.signs 9 0x741040755074705454a0a0b5a075b054b450))).map Grid.toRows)
private def box11987_9_gram7_run0 : Option (Grid 12) := box11987_9_gram7_run0Rows.map Grid.ofRows
private theorem box11987_9_gram7_run0_eq : (box11987_9_gram5_right.bind (run row11987Orientation.signs 9 0x741040755074705454a0a0b5a075b054b450)) = box11987_9_gram7_run0 := by decide +kernel

private theorem box11987_9_gram7_run : box11987_9_gram5_right.bind (run row11987Orientation.signs 9 0x741040755074705454a0a0b5a075b054b450) = box11987_9_gram7_run0 :=
  box11987_9_gram7_run0_eq

def box11987_9_gram7 : Tree 12 := .close 9 0x741040755074705454a0a0b5a075b054b450
private theorem box11987_9_gram7_checked : box11987_9_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram7_run (by decide +kernel)

def box11987_9_gram5 : Tree 12 := .split 15 0x54baa0b7b054b45054bab45054ba54808470b450b0544071548084707130 0 5 (45842348950986) box11987_9_gram6 box11987_9_gram7
private theorem box11987_9_gram5_checked : box11987_9_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram5_run box11987_9_gram5_left_eq box11987_9_gram5_right_eq box11987_9_gram6_checked box11987_9_gram7_checked

def box11987_9_gram3 : Tree 12 := .split 1 0xb052 0 7 (72296076587502) box11987_9_gram4 box11987_9_gram5
private theorem box11987_9_gram3_checked : box11987_9_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram3_run box11987_9_gram3_left_eq box11987_9_gram3_right_eq box11987_9_gram4_checked box11987_9_gram5_checked

private def box11987_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075))).map Grid.toRows)
private def box11987_9_gram8_run0 : Option (Grid 12) := box11987_9_gram8_run0Rows.map Grid.ofRows
private theorem box11987_9_gram8_run0_eq : (box11987_9_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075)) = box11987_9_gram8_run0 := by decide +kernel

private theorem box11987_9_gram8_run : box11987_9_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075) = box11987_9_gram8_run0 :=
  box11987_9_gram8_run0_eq

private def box11987_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram8_run0 0 0 0 7 (72296076587502) false).map Grid.toRows)
private def box11987_9_gram8_left : Option (Grid 12) := box11987_9_gram8_leftRows.map Grid.ofRows
private theorem box11987_9_gram8_left_eq : splitChild? row11987Orientation.signs box11987_9_gram8_run0 0 0 0 7 (72296076587502) false = box11987_9_gram8_left := by decide +kernel

private def box11987_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram8_run0 0 0 0 7 (72296076587502) true).map Grid.toRows)
private def box11987_9_gram8_right : Option (Grid 12) := box11987_9_gram8_rightRows.map Grid.ofRows
private theorem box11987_9_gram8_right_eq : splitChild? row11987Orientation.signs box11987_9_gram8_run0 0 0 0 7 (72296076587502) true = box11987_9_gram8_right := by decide +kernel

private def box11987_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram8_left.bind (run row11987Orientation.signs 3 0x847040718730))).map Grid.toRows)
private def box11987_9_gram9_run0 : Option (Grid 12) := box11987_9_gram9_run0Rows.map Grid.ofRows
private theorem box11987_9_gram9_run0_eq : (box11987_9_gram8_left.bind (run row11987Orientation.signs 3 0x847040718730)) = box11987_9_gram9_run0 := by decide +kernel

private theorem box11987_9_gram9_run : box11987_9_gram8_left.bind (run row11987Orientation.signs 3 0x847040718730) = box11987_9_gram9_run0 :=
  box11987_9_gram9_run0_eq

private def box11987_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram9_run0 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11987_9_gram9_left : Option (Grid 12) := box11987_9_gram9_leftRows.map Grid.ofRows
private theorem box11987_9_gram9_left_eq : splitChild? row11987Orientation.signs box11987_9_gram9_run0 0 0 0 5 (90892233129131) false = box11987_9_gram9_left := by decide +kernel

private def box11987_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram9_run0 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11987_9_gram9_right : Option (Grid 12) := box11987_9_gram9_rightRows.map Grid.ofRows
private theorem box11987_9_gram9_right_eq : splitChild? row11987Orientation.signs box11987_9_gram9_run0 0 0 0 5 (90892233129131) true = box11987_9_gram9_right := by decide +kernel

private def box11987_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_9_gram10_run0 : Option (Grid 12) := box11987_9_gram10_run0Rows.map Grid.ofRows
private theorem box11987_9_gram10_run0_eq : (box11987_9_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_9_gram10_run0 := by decide +kernel

private theorem box11987_9_gram10_run : box11987_9_gram9_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_9_gram10_run0 :=
  box11987_9_gram10_run0_eq

def box11987_9_gram10 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_9_gram10_checked : box11987_9_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram10_run (by decide +kernel)

private def box11987_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram9_right.bind (run row11987Orientation.signs 20 0x70547043407154707450431070b5b0754075b05454a0b450a0b5b0a5a075b054b450b085a0855480))).map Grid.toRows)
private def box11987_9_gram11_run0 : Option (Grid 12) := box11987_9_gram11_run0Rows.map Grid.ofRows
private theorem box11987_9_gram11_run0_eq : (box11987_9_gram9_right.bind (run row11987Orientation.signs 20 0x70547043407154707450431070b5b0754075b05454a0b450a0b5b0a5a075b054b450b085a0855480)) = box11987_9_gram11_run0 := by decide +kernel

private theorem box11987_9_gram11_run : box11987_9_gram9_right.bind (run row11987Orientation.signs 20 0x70547043407154707450431070b5b0754075b05454a0b450a0b5b0a5a075b054b450b085a0855480) = box11987_9_gram11_run0 :=
  box11987_9_gram11_run0_eq

def box11987_9_gram11 : Tree 12 := .close 20 0x70547043407154707450431070b5b0754075b05454a0b450a0b5b0a5a075b054b450b085a0855480
private theorem box11987_9_gram11_checked : box11987_9_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram11_run (by decide +kernel)

def box11987_9_gram9 : Tree 12 := .split 3 0x847040718730 0 5 (90892233129131) box11987_9_gram10 box11987_9_gram11
private theorem box11987_9_gram9_checked : box11987_9_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram9_run box11987_9_gram9_left_eq box11987_9_gram9_right_eq box11987_9_gram10_checked box11987_9_gram11_checked

private def box11987_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram8_right.bind (run row11987Orientation.signs 3 0x421021303270))).map Grid.toRows)
private def box11987_9_gram12_run0 : Option (Grid 12) := box11987_9_gram12_run0Rows.map Grid.ofRows
private theorem box11987_9_gram12_run0_eq : (box11987_9_gram8_right.bind (run row11987Orientation.signs 3 0x421021303270)) = box11987_9_gram12_run0 := by decide +kernel

private theorem box11987_9_gram12_run : box11987_9_gram8_right.bind (run row11987Orientation.signs 3 0x421021303270) = box11987_9_gram12_run0 :=
  box11987_9_gram12_run0_eq

private def box11987_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram12_run0 0 0 0 5 (90892233129131) false).map Grid.toRows)
private def box11987_9_gram12_left : Option (Grid 12) := box11987_9_gram12_leftRows.map Grid.ofRows
private theorem box11987_9_gram12_left_eq : splitChild? row11987Orientation.signs box11987_9_gram12_run0 0 0 0 5 (90892233129131) false = box11987_9_gram12_left := by decide +kernel

private def box11987_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram12_run0 0 0 0 5 (90892233129131) true).map Grid.toRows)
private def box11987_9_gram12_right : Option (Grid 12) := box11987_9_gram12_rightRows.map Grid.ofRows
private theorem box11987_9_gram12_right_eq : splitChild? row11987Orientation.signs box11987_9_gram12_run0 0 0 0 5 (90892233129131) true = box11987_9_gram12_right := by decide +kernel

private theorem box11987_9_gram13_run : box11987_9_gram12_left.bind (run row11987Orientation.signs 0 0x0) = box11987_9_gram12_left :=
  run_from_zero row11987Orientation.signs 0 box11987_9_gram12_left

private def box11987_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram12_left 0 0 0 7 (94656666905205) false).map Grid.toRows)
private def box11987_9_gram13_left : Option (Grid 12) := box11987_9_gram13_leftRows.map Grid.ofRows
private theorem box11987_9_gram13_left_eq : splitChild? row11987Orientation.signs box11987_9_gram12_left 0 0 0 7 (94656666905205) false = box11987_9_gram13_left := by decide +kernel

private def box11987_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram12_left 0 0 0 7 (94656666905205) true).map Grid.toRows)
private def box11987_9_gram13_right : Option (Grid 12) := box11987_9_gram13_rightRows.map Grid.ofRows
private theorem box11987_9_gram13_right_eq : splitChild? row11987Orientation.signs box11987_9_gram12_left 0 0 0 7 (94656666905205) true = box11987_9_gram13_right := by decide +kernel

private def box11987_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram13_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130))).map Grid.toRows)
private def box11987_9_gram14_run0 : Option (Grid 12) := box11987_9_gram14_run0Rows.map Grid.ofRows
private theorem box11987_9_gram14_run0_eq : (box11987_9_gram13_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130)) = box11987_9_gram14_run0 := by decide +kernel

private theorem box11987_9_gram14_run : box11987_9_gram13_left.bind (run row11987Orientation.signs 5 0x54a05470a07540717130) = box11987_9_gram14_run0 :=
  box11987_9_gram14_run0_eq

def box11987_9_gram14 : Tree 12 := .close 5 0x54a05470a07540717130
private theorem box11987_9_gram14_checked : box11987_9_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram14_run (by decide +kernel)

private def box11987_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram13_right.bind (run row11987Orientation.signs 8 0x517454a04310a0744071517087507130))).map Grid.toRows)
private def box11987_9_gram15_run0 : Option (Grid 12) := box11987_9_gram15_run0Rows.map Grid.ofRows
private theorem box11987_9_gram15_run0_eq : (box11987_9_gram13_right.bind (run row11987Orientation.signs 8 0x517454a04310a0744071517087507130)) = box11987_9_gram15_run0 := by decide +kernel

private theorem box11987_9_gram15_run : box11987_9_gram13_right.bind (run row11987Orientation.signs 8 0x517454a04310a0744071517087507130) = box11987_9_gram15_run0 :=
  box11987_9_gram15_run0_eq

private def box11987_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram15_run0 0 0 0 5 (79629762084595) false).map Grid.toRows)
private def box11987_9_gram15_left : Option (Grid 12) := box11987_9_gram15_leftRows.map Grid.ofRows
private theorem box11987_9_gram15_left_eq : splitChild? row11987Orientation.signs box11987_9_gram15_run0 0 0 0 5 (79629762084595) false = box11987_9_gram15_left := by decide +kernel

private def box11987_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram15_run0 0 0 0 5 (79629762084595) true).map Grid.toRows)
private def box11987_9_gram15_right : Option (Grid 12) := box11987_9_gram15_rightRows.map Grid.ofRows
private theorem box11987_9_gram15_right_eq : splitChild? row11987Orientation.signs box11987_9_gram15_run0 0 0 0 5 (79629762084595) true = box11987_9_gram15_right := by decide +kernel

private def box11987_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram15_left.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b250825042502150213051203210b27687b5a0b5b0755174b054705482a3807376b254a0b850b450b250a250215021303210b27676b5a0b5b0a5a0755174b05454a0b4502150))).map Grid.toRows)
private def box11987_9_gram16_run0 : Option (Grid 12) := box11987_9_gram16_run0Rows.map Grid.ofRows
private theorem box11987_9_gram16_run0_eq : (box11987_9_gram15_left.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b250825042502150213051203210b27687b5a0b5b0755174b054705482a3807376b254a0b850b450b250a250215021303210b27676b5a0b5b0a5a0755174b05454a0b4502150)) = box11987_9_gram16_run0 := by decide +kernel

private def box11987_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram16_run0.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b25082504250))).map Grid.toRows)
private def box11987_9_gram16_run32 : Option (Grid 12) := box11987_9_gram16_run32Rows.map Grid.ofRows
private theorem box11987_9_gram16_run32_eq : (box11987_9_gram16_run0.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b25082504250)) = box11987_9_gram16_run32 := by decide +kernel

private def box11987_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram16_run32.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170))).map Grid.toRows)
private def box11987_9_gram16_run64 : Option (Grid 12) := box11987_9_gram16_run64Rows.map Grid.ofRows
private theorem box11987_9_gram16_run64_eq : (box11987_9_gram16_run32.bind (run row11987Orientation.signs 32 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170)) = box11987_9_gram16_run64 := by decide +kernel

private def box11987_9_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram16_run64.bind (run row11987Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11987_9_gram16_run96 : Option (Grid 12) := box11987_9_gram16_run96Rows.map Grid.ofRows
private theorem box11987_9_gram16_run96_eq : (box11987_9_gram16_run64.bind (run row11987Orientation.signs 1 0x6052)) = box11987_9_gram16_run96 := by decide +kernel

private theorem box11987_9_gram16_run : box11987_9_gram15_left.bind (run row11987Orientation.signs 97 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b250825042502150213051203210b27687b5a0b5b0755174b054705482a3807376b254a0b850b450b250a250215021303210b27676b5a0b5b0a5a0755174b05454a0b4502150) = box11987_9_gram16_run96 :=
  run_from_eq row11987Orientation.signs 32 65 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b250825042502150213051203210b27687b5a0b5b0755174b054705482a3807376b254a0b850b450b250a250215021303210b27676b5a0b5b0a5a0755174b05454a0b4502150 box11987_9_gram16_run0_eq (run_from_eq row11987Orientation.signs 32 33 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b25082504250 box11987_9_gram16_run32_eq (run_from_eq row11987Orientation.signs 32 1 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170 box11987_9_gram16_run64_eq (box11987_9_gram16_run96_eq)))

def box11987_9_gram16 : Tree 12 := .close 97 0x6052604265b14271405154a07130213064206120321060b8649842b6b27684758694617451746074b154b0547054807360b2647276b14271405186b084a054a05170b850b45084507450b2507250b150215071302130612051203210b276a0b572855174b154b0547054807376b260b261726072407154a0b4507450b250825042502150213051203210b27687b5a0b5b0755174b054705482a3807376b254a0b850b450b250a250215021303210b27676b5a0b5b0a5a0755174b05454a0b4502150
private theorem box11987_9_gram16_checked : box11987_9_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram16_run (by decide +kernel)

private def box11987_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram15_right.bind (run row11987Orientation.signs 9 0x7285825082a33210a08580738750a2502150))).map Grid.toRows)
private def box11987_9_gram17_run0 : Option (Grid 12) := box11987_9_gram17_run0Rows.map Grid.ofRows
private theorem box11987_9_gram17_run0_eq : (box11987_9_gram15_right.bind (run row11987Orientation.signs 9 0x7285825082a33210a08580738750a2502150)) = box11987_9_gram17_run0 := by decide +kernel

private theorem box11987_9_gram17_run : box11987_9_gram15_right.bind (run row11987Orientation.signs 9 0x7285825082a33210a08580738750a2502150) = box11987_9_gram17_run0 :=
  box11987_9_gram17_run0_eq

private def box11987_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram17_run0 0 0 0 7 (105836962064056) false).map Grid.toRows)
private def box11987_9_gram17_left : Option (Grid 12) := box11987_9_gram17_leftRows.map Grid.ofRows
private theorem box11987_9_gram17_left_eq : splitChild? row11987Orientation.signs box11987_9_gram17_run0 0 0 0 7 (105836962064056) false = box11987_9_gram17_left := by decide +kernel

private def box11987_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram17_run0 0 0 0 7 (105836962064056) true).map Grid.toRows)
private def box11987_9_gram17_right : Option (Grid 12) := box11987_9_gram17_rightRows.map Grid.ofRows
private theorem box11987_9_gram17_right_eq : splitChild? row11987Orientation.signs box11987_9_gram17_run0 0 0 0 7 (105836962064056) true = box11987_9_gram17_right := by decide +kernel

private def box11987_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram17_left.bind (run row11987Orientation.signs 32 0xb0868694607460b2647276b14271b251405186b076b0b8508475b175b0755174b154b05461725471407174515170b4508450425061205120b276b0a5a07560724071217072507130))).map Grid.toRows)
private def box11987_9_gram18_run0 : Option (Grid 12) := box11987_9_gram18_run0Rows.map Grid.ofRows
private theorem box11987_9_gram18_run0_eq : (box11987_9_gram17_left.bind (run row11987Orientation.signs 32 0xb0868694607460b2647276b14271b251405186b076b0b8508475b175b0755174b154b05461725471407174515170b4508450425061205120b276b0a5a07560724071217072507130)) = box11987_9_gram18_run0 := by decide +kernel

private def box11987_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram18_run0.bind (run row11987Orientation.signs 4 0xb0868694607460b2))).map Grid.toRows)
private def box11987_9_gram18_run32 : Option (Grid 12) := box11987_9_gram18_run32Rows.map Grid.ofRows
private theorem box11987_9_gram18_run32_eq : (box11987_9_gram18_run0.bind (run row11987Orientation.signs 4 0xb0868694607460b2)) = box11987_9_gram18_run32 := by decide +kernel

private theorem box11987_9_gram18_run : box11987_9_gram17_left.bind (run row11987Orientation.signs 36 0xb0868694607460b2647276b14271b251405186b076b0b8508475b175b0755174b154b05461725471407174515170b4508450425061205120b276b0a5a07560724071217072507130) = box11987_9_gram18_run32 :=
  run_from_eq row11987Orientation.signs 32 4 0xb0868694607460b2647276b14271b251405186b076b0b8508475b175b0755174b154b05461725471407174515170b4508450425061205120b276b0a5a07560724071217072507130 box11987_9_gram18_run0_eq (box11987_9_gram18_run32_eq)

def box11987_9_gram18 : Tree 12 := .close 36 0xb0868694607460b2647276b14271b251405186b076b0b8508475b175b0755174b154b05461725471407174515170b4508450425061205120b276b0a5a07560724071217072507130
private theorem box11987_9_gram18_checked : box11987_9_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram18_run (by decide +kernel)

private def box11987_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram17_right.bind (run row11987Orientation.signs 32 0x92b6b9859243427195804370425021304310321093849084403184a043708450213043103210b28590a44031437082502130431095a8a0b7b875a875b07580734031437032702170875072307130))).map Grid.toRows)
private def box11987_9_gram19_run0 : Option (Grid 12) := box11987_9_gram19_run0Rows.map Grid.ofRows
private theorem box11987_9_gram19_run0_eq : (box11987_9_gram17_right.bind (run row11987Orientation.signs 32 0x92b6b9859243427195804370425021304310321093849084403184a043708450213043103210b28590a44031437082502130431095a8a0b7b875a875b07580734031437032702170875072307130)) = box11987_9_gram19_run0 := by decide +kernel

private def box11987_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram19_run0.bind (run row11987Orientation.signs 7 0x92b6b98592434271958043704250))).map Grid.toRows)
private def box11987_9_gram19_run32 : Option (Grid 12) := box11987_9_gram19_run32Rows.map Grid.ofRows
private theorem box11987_9_gram19_run32_eq : (box11987_9_gram19_run0.bind (run row11987Orientation.signs 7 0x92b6b98592434271958043704250)) = box11987_9_gram19_run32 := by decide +kernel

private theorem box11987_9_gram19_run : box11987_9_gram17_right.bind (run row11987Orientation.signs 39 0x92b6b9859243427195804370425021304310321093849084403184a043708450213043103210b28590a44031437082502130431095a8a0b7b875a875b07580734031437032702170875072307130) = box11987_9_gram19_run32 :=
  run_from_eq row11987Orientation.signs 32 7 0x92b6b9859243427195804370425021304310321093849084403184a043708450213043103210b28590a44031437082502130431095a8a0b7b875a875b07580734031437032702170875072307130 box11987_9_gram19_run0_eq (box11987_9_gram19_run32_eq)

def box11987_9_gram19 : Tree 12 := .close 39 0x92b6b9859243427195804370425021304310321093849084403184a043708450213043103210b28590a44031437082502130431095a8a0b7b875a875b07580734031437032702170875072307130
private theorem box11987_9_gram19_checked : box11987_9_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram19_run (by decide +kernel)

def box11987_9_gram17 : Tree 12 := .split 9 0x7285825082a33210a08580738750a2502150 0 7 (105836962064056) box11987_9_gram18 box11987_9_gram19
private theorem box11987_9_gram17_checked : box11987_9_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram17_run box11987_9_gram17_left_eq box11987_9_gram17_right_eq box11987_9_gram18_checked box11987_9_gram19_checked

def box11987_9_gram15 : Tree 12 := .split 8 0x517454a04310a0744071517087507130 0 5 (79629762084595) box11987_9_gram16 box11987_9_gram17
private theorem box11987_9_gram15_checked : box11987_9_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram15_run box11987_9_gram15_left_eq box11987_9_gram15_right_eq box11987_9_gram16_checked box11987_9_gram17_checked

def box11987_9_gram13 : Tree 12 := .split 0 0x0 0 7 (94656666905205) box11987_9_gram14 box11987_9_gram15
private theorem box11987_9_gram13_checked : box11987_9_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram13_run box11987_9_gram13_left_eq box11987_9_gram13_right_eq box11987_9_gram14_checked box11987_9_gram15_checked

private def box11987_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b8758750))).map Grid.toRows)
private def box11987_9_gram20_run0 : Option (Grid 12) := box11987_9_gram20_run0Rows.map Grid.ofRows
private theorem box11987_9_gram20_run0_eq : (box11987_9_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b8758750)) = box11987_9_gram20_run0 := by decide +kernel

private theorem box11987_9_gram20_run : box11987_9_gram12_right.bind (run row11987Orientation.signs 4 0xb085a085b8758750) = box11987_9_gram20_run0 :=
  box11987_9_gram20_run0_eq

private def box11987_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram20_run0 0 0 0 7 (94656666905205) false).map Grid.toRows)
private def box11987_9_gram20_left : Option (Grid 12) := box11987_9_gram20_leftRows.map Grid.ofRows
private theorem box11987_9_gram20_left_eq : splitChild? row11987Orientation.signs box11987_9_gram20_run0 0 0 0 7 (94656666905205) false = box11987_9_gram20_left := by decide +kernel

private def box11987_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram20_run0 0 0 0 7 (94656666905205) true).map Grid.toRows)
private def box11987_9_gram20_right : Option (Grid 12) := box11987_9_gram20_rightRows.map Grid.ofRows
private theorem box11987_9_gram20_right_eq : splitChild? row11987Orientation.signs box11987_9_gram20_run0 0 0 0 7 (94656666905205) true = box11987_9_gram20_right := by decide +kernel

private def box11987_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram20_left.bind (run row11987Orientation.signs 8 0x8470437051204310a074407121707130))).map Grid.toRows)
private def box11987_9_gram21_run0 : Option (Grid 12) := box11987_9_gram21_run0Rows.map Grid.ofRows
private theorem box11987_9_gram21_run0_eq : (box11987_9_gram20_left.bind (run row11987Orientation.signs 8 0x8470437051204310a074407121707130)) = box11987_9_gram21_run0 := by decide +kernel

private theorem box11987_9_gram21_run : box11987_9_gram20_left.bind (run row11987Orientation.signs 8 0x8470437051204310a074407121707130) = box11987_9_gram21_run0 :=
  box11987_9_gram21_run0_eq

private def box11987_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram21_run0 0 0 0 5 (102154704173667) false).map Grid.toRows)
private def box11987_9_gram21_left : Option (Grid 12) := box11987_9_gram21_leftRows.map Grid.ofRows
private theorem box11987_9_gram21_left_eq : splitChild? row11987Orientation.signs box11987_9_gram21_run0 0 0 0 5 (102154704173667) false = box11987_9_gram21_left := by decide +kernel

private def box11987_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram21_run0 0 0 0 5 (102154704173667) true).map Grid.toRows)
private def box11987_9_gram21_right : Option (Grid 12) := box11987_9_gram21_rightRows.map Grid.ofRows
private theorem box11987_9_gram21_right_eq : splitChild? row11987Orientation.signs box11987_9_gram21_run0 0 0 0 5 (102154704173667) true = box11987_9_gram21_right := by decide +kernel

private def box11987_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram21_left.bind (run row11987Orientation.signs 32 0xb08686946074807360b264724271407186b076b02170b85084507450b2507250713042b687b584756074b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506420b276b0a5a0756072427154a072504250))).map Grid.toRows)
private def box11987_9_gram22_run0 : Option (Grid 12) := box11987_9_gram22_run0Rows.map Grid.ofRows
private theorem box11987_9_gram22_run0_eq : (box11987_9_gram21_left.bind (run row11987Orientation.signs 32 0xb08686946074807360b264724271407186b076b02170b85084507450b2507250713042b687b584756074b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506420b276b0a5a0756072427154a072504250)) = box11987_9_gram22_run0 := by decide +kernel

private def box11987_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram22_run0.bind (run row11987Orientation.signs 15 0xb08686946074807360b264724271407186b076b02170b85084507450b250))).map Grid.toRows)
private def box11987_9_gram22_run32 : Option (Grid 12) := box11987_9_gram22_run32Rows.map Grid.ofRows
private theorem box11987_9_gram22_run32_eq : (box11987_9_gram22_run0.bind (run row11987Orientation.signs 15 0xb08686946074807360b264724271407186b076b02170b85084507450b250)) = box11987_9_gram22_run32 := by decide +kernel

private theorem box11987_9_gram22_run : box11987_9_gram21_left.bind (run row11987Orientation.signs 47 0xb08686946074807360b264724271407186b076b02170b85084507450b2507250713042b687b584756074b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506420b276b0a5a0756072427154a072504250) = box11987_9_gram22_run32 :=
  run_from_eq row11987Orientation.signs 32 15 0xb08686946074807360b264724271407186b076b02170b85084507450b2507250713042b687b584756074b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506420b276b0a5a0756072427154a072504250 box11987_9_gram22_run0_eq (box11987_9_gram22_run32_eq)

def box11987_9_gram22 : Tree 12 := .close 47 0xb08686946074807360b264724271407186b076b02170b85084507450b2507250713042b687b584756074b054705476b260b240715470b850b4507450b250b276b075b05476b254a0b450b2506420b276b0a5a0756072427154a072504250
private theorem box11987_9_gram22_checked : box11987_9_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram22_run (by decide +kernel)

private def box11987_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram21_right.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073a980b850b45054ba87b590a4b054a172a9802170b850b450a250215054baa0b5728590a45174b05454a0b450825082a5b085a085a875b054807354808750a250))).map Grid.toRows)
private def box11987_9_gram23_run0 : Option (Grid 12) := box11987_9_gram23_run0Rows.map Grid.ofRows
private theorem box11987_9_gram23_run0_eq : (box11987_9_gram21_right.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073a980b850b45054ba87b590a4b054a172a9802170b850b450a250215054baa0b5728590a45174b05454a0b450825082a5b085a085a875b054807354808750a250)) = box11987_9_gram23_run0 := by decide +kernel

private def box11987_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram23_run0.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073))).map Grid.toRows)
private def box11987_9_gram23_run32 : Option (Grid 12) := box11987_9_gram23_run32Rows.map Grid.ofRows
private theorem box11987_9_gram23_run32_eq : (box11987_9_gram23_run0.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073)) = box11987_9_gram23_run32 := by decide +kernel

private def box11987_9_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram23_run32.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285))).map Grid.toRows)
private def box11987_9_gram23_run64 : Option (Grid 12) := box11987_9_gram23_run64Rows.map Grid.ofRows
private theorem box11987_9_gram23_run64_eq : (box11987_9_gram23_run32.bind (run row11987Orientation.signs 32 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285)) = box11987_9_gram23_run64 := by decide +kernel

private def box11987_9_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram23_run64.bind (run row11987Orientation.signs 2 0x97217290))).map Grid.toRows)
private def box11987_9_gram23_run96 : Option (Grid 12) := box11987_9_gram23_run96Rows.map Grid.ofRows
private theorem box11987_9_gram23_run96_eq : (box11987_9_gram23_run64.bind (run row11987Orientation.signs 2 0x97217290)) = box11987_9_gram23_run96 := by decide +kernel

private theorem box11987_9_gram23_run : box11987_9_gram21_right.bind (run row11987Orientation.signs 98 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073a980b850b45054ba87b590a4b054a172a9802170b850b450a250215054baa0b5728590a45174b05454a0b450825082a5b085a085a875b054807354808750a250) = box11987_9_gram23_run96 :=
  run_from_eq row11987Orientation.signs 32 66 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073a980b850b45054ba87b590a4b054a172a9802170b850b450a250215054baa0b5728590a45174b05454a0b450825082a5b085a085a875b054807354808750a250 box11987_9_gram23_run0_eq (run_from_eq row11987Orientation.signs 32 34 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073 box11987_9_gram23_run32_eq (run_from_eq row11987Orientation.signs 32 2 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285 box11987_9_gram23_run64_eq (box11987_9_gram23_run96_eq)))

def box11987_9_gram23 : Tree 12 := .close 98 0x972172909780927021702150974092b6b985728591a490a4a983978395839172905293424271a980958032702170825095a853a84298a3b7b2a792b6b985978592857285a875b3759384908480739580b8508450a2508250531095a853a8b2a787b5a0b57285a87590845174b0548073b8508450a250825054ba87b5a0b590a4b0548073a980b850b45054ba87b590a4b054a172a9802170b850b450a250215054baa0b5728590a45174b05454a0b450825082a5b085a085a875b054807354808750a250
private theorem box11987_9_gram23_checked : box11987_9_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram23_run (by decide +kernel)

def box11987_9_gram21 : Tree 12 := .split 8 0x8470437051204310a074407121707130 0 5 (102154704173667) box11987_9_gram22 box11987_9_gram23
private theorem box11987_9_gram21_checked : box11987_9_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram21_run box11987_9_gram21_left_eq box11987_9_gram21_right_eq box11987_9_gram22_checked box11987_9_gram23_checked

private def box11987_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram20_right.bind (run row11987Orientation.signs 14 0xb27676b2b2a7b276a250b875a0758273807340713270875072307130))).map Grid.toRows)
private def box11987_9_gram24_run0 : Option (Grid 12) := box11987_9_gram24_run0Rows.map Grid.ofRows
private theorem box11987_9_gram24_run0_eq : (box11987_9_gram20_right.bind (run row11987Orientation.signs 14 0xb27676b2b2a7b276a250b875a0758273807340713270875072307130)) = box11987_9_gram24_run0 := by decide +kernel

private theorem box11987_9_gram24_run : box11987_9_gram20_right.bind (run row11987Orientation.signs 14 0xb27676b2b2a7b276a250b875a0758273807340713270875072307130) = box11987_9_gram24_run0 :=
  box11987_9_gram24_run0_eq

private def box11987_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram24_run0 0 0 0 5 (102154704173667) false).map Grid.toRows)
private def box11987_9_gram24_left : Option (Grid 12) := box11987_9_gram24_leftRows.map Grid.ofRows
private theorem box11987_9_gram24_left_eq : splitChild? row11987Orientation.signs box11987_9_gram24_run0 0 0 0 5 (102154704173667) false = box11987_9_gram24_left := by decide +kernel

private def box11987_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram24_run0 0 0 0 5 (102154704173667) true).map Grid.toRows)
private def box11987_9_gram24_right : Option (Grid 12) := box11987_9_gram24_rightRows.map Grid.ofRows
private theorem box11987_9_gram24_right_eq : splitChild? row11987Orientation.signs box11987_9_gram24_run0 0 0 0 5 (102154704173667) true = box11987_9_gram24_right := by decide +kernel

private def box11987_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram24_left.bind (run row11987Orientation.signs 8 0xb27676b2b27676b2b2857285b0758250))).map Grid.toRows)
private def box11987_9_gram25_run0 : Option (Grid 12) := box11987_9_gram25_run0Rows.map Grid.ofRows
private theorem box11987_9_gram25_run0_eq : (box11987_9_gram24_left.bind (run row11987Orientation.signs 8 0xb27676b2b27676b2b2857285b0758250)) = box11987_9_gram25_run0 := by decide +kernel

private theorem box11987_9_gram25_run : box11987_9_gram24_left.bind (run row11987Orientation.signs 8 0xb27676b2b27676b2b2857285b0758250) = box11987_9_gram25_run0 :=
  box11987_9_gram25_run0_eq

private def box11987_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram25_run0 0 0 0 7 (105836962064056) false).map Grid.toRows)
private def box11987_9_gram25_left : Option (Grid 12) := box11987_9_gram25_leftRows.map Grid.ofRows
private theorem box11987_9_gram25_left_eq : splitChild? row11987Orientation.signs box11987_9_gram25_run0 0 0 0 7 (105836962064056) false = box11987_9_gram25_left := by decide +kernel

private def box11987_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_9_gram25_run0 0 0 0 7 (105836962064056) true).map Grid.toRows)
private def box11987_9_gram25_right : Option (Grid 12) := box11987_9_gram25_rightRows.map Grid.ofRows
private theorem box11987_9_gram25_right_eq : splitChild? row11987Orientation.signs box11987_9_gram25_run0 0 0 0 7 (105836962064056) true = box11987_9_gram25_right := by decide +kernel

private def box11987_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram25_left.bind (run row11987Orientation.signs 20 0x429892b6b98592434271958032702170845093849084403184a04370845042504310a0b790a44071))).map Grid.toRows)
private def box11987_9_gram26_run0 : Option (Grid 12) := box11987_9_gram26_run0Rows.map Grid.ofRows
private theorem box11987_9_gram26_run0_eq : (box11987_9_gram25_left.bind (run row11987Orientation.signs 20 0x429892b6b98592434271958032702170845093849084403184a04370845042504310a0b790a44071)) = box11987_9_gram26_run0 := by decide +kernel

private theorem box11987_9_gram26_run : box11987_9_gram25_left.bind (run row11987Orientation.signs 20 0x429892b6b98592434271958032702170845093849084403184a04370845042504310a0b790a44071) = box11987_9_gram26_run0 :=
  box11987_9_gram26_run0_eq

def box11987_9_gram26 : Tree 12 := .close 20 0x429892b6b98592434271958032702170845093849084403184a04370845042504310a0b790a44071
private theorem box11987_9_gram26_checked : box11987_9_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_9_gram26_run (by decide +kernel)

private def box11987_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram25_right.bind (run row11987Orientation.signs 23 0xb286869486b26472427186b084a0647082504250a0b7b276b285b875a875b0756074807376b260b2875072307130))).map Grid.toRows)
private def box11987_9_gram27_run0 : Option (Grid 12) := box11987_9_gram27_run0Rows.map Grid.ofRows
private theorem box11987_9_gram27_run0_eq : (box11987_9_gram25_right.bind (run row11987Orientation.signs 23 0xb286869486b26472427186b084a0647082504250a0b7b276b285b875a875b0756074807376b260b2875072307130)) = box11987_9_gram27_run0 := by decide +kernel

private theorem box11987_9_gram27_run : box11987_9_gram25_right.bind (run row11987Orientation.signs 23 0xb286869486b26472427186b084a0647082504250a0b7b276b285b875a875b0756074807376b260b2875072307130) = box11987_9_gram27_run0 :=
  box11987_9_gram27_run0_eq

def box11987_9_gram27 : Tree 12 := .close 23 0xb286869486b26472427186b084a0647082504250a0b7b276b285b875a875b0756074807376b260b2875072307130
private theorem box11987_9_gram27_checked : box11987_9_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram27_run (by decide +kernel)

def box11987_9_gram25 : Tree 12 := .split 8 0xb27676b2b27676b2b2857285b0758250 0 7 (105836962064056) box11987_9_gram26 box11987_9_gram27
private theorem box11987_9_gram25_checked : box11987_9_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram25_run box11987_9_gram25_left_eq box11987_9_gram25_right_eq box11987_9_gram26_checked box11987_9_gram27_checked

private def box11987_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram24_right.bind (run row11987Orientation.signs 26 0x654065206498607486b276b260b2407186b084a054a08250713072b670a5b285b085a085b875a875b075a0758073605287508250))).map Grid.toRows)
private def box11987_9_gram28_run0 : Option (Grid 12) := box11987_9_gram28_run0Rows.map Grid.ofRows
private theorem box11987_9_gram28_run0_eq : (box11987_9_gram24_right.bind (run row11987Orientation.signs 26 0x654065206498607486b276b260b2407186b084a054a08250713072b670a5b285b085a085b875a875b075a0758073605287508250)) = box11987_9_gram28_run0 := by decide +kernel

private theorem box11987_9_gram28_run : box11987_9_gram24_right.bind (run row11987Orientation.signs 26 0x654065206498607486b276b260b2407186b084a054a08250713072b670a5b285b085a085b875a875b075a0758073605287508250) = box11987_9_gram28_run0 :=
  box11987_9_gram28_run0_eq

def box11987_9_gram28 : Tree 12 := .close 26 0x654065206498607486b276b260b2407186b084a054a08250713072b670a5b285b085a085b875a875b075a0758073605287508250
private theorem box11987_9_gram28_checked : box11987_9_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram28_run (by decide +kernel)

def box11987_9_gram24 : Tree 12 := .split 14 0xb27676b2b2a7b276a250b875a0758273807340713270875072307130 0 5 (102154704173667) box11987_9_gram25 box11987_9_gram28
private theorem box11987_9_gram24_checked : box11987_9_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram24_run box11987_9_gram24_left_eq box11987_9_gram24_right_eq box11987_9_gram25_checked box11987_9_gram28_checked

def box11987_9_gram20 : Tree 12 := .split 4 0xb085a085b8758750 0 7 (94656666905205) box11987_9_gram21 box11987_9_gram24
private theorem box11987_9_gram20_checked : box11987_9_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram20_run box11987_9_gram20_left_eq box11987_9_gram20_right_eq box11987_9_gram21_checked box11987_9_gram24_checked

def box11987_9_gram12 : Tree 12 := .split 3 0x421021303270 0 5 (90892233129131) box11987_9_gram13 box11987_9_gram20
private theorem box11987_9_gram12_checked : box11987_9_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram12_run box11987_9_gram12_left_eq box11987_9_gram12_right_eq box11987_9_gram13_checked box11987_9_gram20_checked

def box11987_9_gram8 : Tree 12 := .split 2 0xa085b075 0 7 (72296076587502) box11987_9_gram9 box11987_9_gram12
private theorem box11987_9_gram8_checked : box11987_9_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_9_gram8_run box11987_9_gram8_left_eq box11987_9_gram8_right_eq box11987_9_gram9_checked box11987_9_gram12_checked

def box11987_9_gram2 : Tree 12 := .split 1 0x4071 0 5 (68367291040059) box11987_9_gram3 box11987_9_gram8
private theorem box11987_9_gram2_checked : box11987_9_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram2_run box11987_9_gram2_left_eq box11987_9_gram2_right_eq box11987_9_gram3_checked box11987_9_gram8_checked

private def box11987_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram1_right.bind (run row11987Orientation.signs 32 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031b47043705170217071302130431042103210b27676b27032407132702170713021303210703221303210217071302130b07270323270b2756072703232707230))).map Grid.toRows)
private def box11987_9_gram29_run0 : Option (Grid 12) := box11987_9_gram29_run0Rows.map Grid.ofRows
private theorem box11987_9_gram29_run0_eq : (box11987_9_gram1_right.bind (run row11987Orientation.signs 32 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031b47043705170217071302130431042103210b27676b27032407132702170713021303210703221303210217071302130b07270323270b2756072703232707230)) = box11987_9_gram29_run0 := by decide +kernel

private def box11987_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram29_run0.bind (run row11987Orientation.signs 32 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031))).map Grid.toRows)
private def box11987_9_gram29_run32 : Option (Grid 12) := box11987_9_gram29_run32Rows.map Grid.ofRows
private theorem box11987_9_gram29_run32_eq : (box11987_9_gram29_run0.bind (run row11987Orientation.signs 32 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031)) = box11987_9_gram29_run32 := by decide +kernel

private def box11987_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_9_gram29_run32.bind (run row11987Orientation.signs 30 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120))).map Grid.toRows)
private def box11987_9_gram29_run64 : Option (Grid 12) := box11987_9_gram29_run64Rows.map Grid.ofRows
private theorem box11987_9_gram29_run64_eq : (box11987_9_gram29_run32.bind (run row11987Orientation.signs 30 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120)) = box11987_9_gram29_run64 := by decide +kernel

private theorem box11987_9_gram29_run : box11987_9_gram1_right.bind (run row11987Orientation.signs 94 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031b47043705170217071302130431042103210b27676b27032407132702170713021303210703221303210217071302130b07270323270b2756072703232707230) = box11987_9_gram29_run64 :=
  run_from_eq row11987Orientation.signs 32 62 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031b47043705170217071302130431042103210b27676b27032407132702170713021303210703221303210217071302130b07270323270b2756072703232707230 box11987_9_gram29_run0_eq (run_from_eq row11987Orientation.signs 32 30 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031 box11987_9_gram29_run32_eq (box11987_9_gram29_run64_eq))

def box11987_9_gram29 : Tree 12 := .close 94 0x70434372746276b14271713021304310421032106174b154b47264725472b17261725172703276b1b271427140314370217074307130213064206120431042103210b276b15476b2b4725472b172617251727032427140314370217071302130431042103210b2a7b276a2745174b17376b25472b372703242714031b47043705170217071302130431042103210b27676b27032407132702170713021303210703221303210217071302130b07270323270b2756072703232707230
private theorem box11987_9_gram29_checked : box11987_9_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11987_9_gram29_run (by decide +kernel)

def box11987_9_gram1 : Tree 12 := .split 0 0x0 0 7 (117017257222908) box11987_9_gram2 box11987_9_gram29
theorem box11987_9_gram1_checked : box11987_9_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_9_gram1_run box11987_9_gram1_left_eq box11987_9_gram1_right_eq box11987_9_gram2_checked box11987_9_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

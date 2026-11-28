module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

/-! # Gram checks for row 29424 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram0_left.bind (run row29424Orientation.signs 2 0x76408720))).map Grid.toRows)
private def box29424_7_gram1_run0 : Option (Grid 12) := box29424_7_gram1_run0Rows.map Grid.ofRows
private theorem box29424_7_gram1_run0_eq : (box29424_7_gram0_left.bind (run row29424Orientation.signs 2 0x76408720)) = box29424_7_gram1_run0 := by decide +kernel

private theorem box29424_7_gram1_run : box29424_7_gram0_left.bind (run row29424Orientation.signs 2 0x76408720) = box29424_7_gram1_run0 :=
  box29424_7_gram1_run0_eq

private def box29424_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram1_run0 0 0 2 4 (-102216079321719) false).map Grid.toRows)
private def box29424_7_gram1_left : Option (Grid 12) := box29424_7_gram1_leftRows.map Grid.ofRows
private theorem box29424_7_gram1_left_eq : splitChild? row29424Orientation.signs box29424_7_gram1_run0 0 0 2 4 (-102216079321719) false = box29424_7_gram1_left := by decide +kernel

private def box29424_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram1_run0 0 0 2 4 (-102216079321719) true).map Grid.toRows)
private def box29424_7_gram1_right : Option (Grid 12) := box29424_7_gram1_rightRows.map Grid.ofRows
private theorem box29424_7_gram1_right_eq : splitChild? row29424Orientation.signs box29424_7_gram1_run0 0 0 2 4 (-102216079321719) true = box29424_7_gram1_right := by decide +kernel

private def box29424_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram1_left.bind (run row29424Orientation.signs 9 0x874087648472806242316021812021748420))).map Grid.toRows)
private def box29424_7_gram2_run0 : Option (Grid 12) := box29424_7_gram2_run0Rows.map Grid.ofRows
private theorem box29424_7_gram2_run0_eq : (box29424_7_gram1_left.bind (run row29424Orientation.signs 9 0x874087648472806242316021812021748420)) = box29424_7_gram2_run0 := by decide +kernel

private theorem box29424_7_gram2_run : box29424_7_gram1_left.bind (run row29424Orientation.signs 9 0x874087648472806242316021812021748420) = box29424_7_gram2_run0 :=
  box29424_7_gram2_run0_eq

private def box29424_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram2_run0 0 0 2 4 (-138689645219684) false).map Grid.toRows)
private def box29424_7_gram2_left : Option (Grid 12) := box29424_7_gram2_leftRows.map Grid.ofRows
private theorem box29424_7_gram2_left_eq : splitChild? row29424Orientation.signs box29424_7_gram2_run0 0 0 2 4 (-138689645219684) false = box29424_7_gram2_left := by decide +kernel

private def box29424_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram2_run0 0 0 2 4 (-138689645219684) true).map Grid.toRows)
private def box29424_7_gram2_right : Option (Grid 12) := box29424_7_gram2_rightRows.map Grid.ofRows
private theorem box29424_7_gram2_right_eq : splitChild? row29424Orientation.signs box29424_7_gram2_run0 0 0 2 4 (-138689645219684) true = box29424_7_gram2_right := by decide +kernel

private def box29424_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram2_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_7_gram3_run0 : Option (Grid 12) := box29424_7_gram3_run0Rows.map Grid.ofRows
private theorem box29424_7_gram3_run0_eq : (box29424_7_gram2_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_7_gram3_run0 := by decide +kernel

private theorem box29424_7_gram3_run : box29424_7_gram2_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_7_gram3_run0 :=
  box29424_7_gram3_run0_eq

def box29424_7_gram3 : Tree 12 := .close 1 0x4120
private theorem box29424_7_gram3_checked : box29424_7_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram3_run (by decide +kernel)

private def box29424_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram2_right.bind (run row29424Orientation.signs 32 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a684617481627062506175417140608461748764a682867270626084768286728621a470764081407140a08760848764a082708286728042862176408140a28760848672847287427642))).map Grid.toRows)
private def box29424_7_gram4_run0 : Option (Grid 12) := box29424_7_gram4_run0Rows.map Grid.ofRows
private theorem box29424_7_gram4_run0_eq : (box29424_7_gram2_right.bind (run row29424Orientation.signs 32 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a684617481627062506175417140608461748764a682867270626084768286728621a470764081407140a08760848764a082708286728042862176408140a28760848672847287427642)) = box29424_7_gram4_run0 := by decide +kernel

private def box29424_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram4_run0.bind (run row29424Orientation.signs 31 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a6846174816270625061))).map Grid.toRows)
private def box29424_7_gram4_run32 : Option (Grid 12) := box29424_7_gram4_run32Rows.map Grid.ofRows
private theorem box29424_7_gram4_run32_eq : (box29424_7_gram4_run0.bind (run row29424Orientation.signs 31 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a6846174816270625061)) = box29424_7_gram4_run32 := by decide +kernel

private theorem box29424_7_gram4_run : box29424_7_gram2_right.bind (run row29424Orientation.signs 63 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a684617481627062506175417140608461748764a682867270626084768286728621a470764081407140a08760848764a082708286728042862176408140a28760848672847287427642) = box29424_7_gram4_run32 :=
  run_from_eq row29424Orientation.signs 32 31 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a684617481627062506175417140608461748764a682867270626084768286728621a470764081407140a08760848764a082708286728042862176408140a28760848672847287427642 box29424_7_gram4_run0_eq (box29424_7_gram4_run32_eq)

private def box29424_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram4_run32 0 0 0 8 (100229743040863) false).map Grid.toRows)
private def box29424_7_gram4_left : Option (Grid 12) := box29424_7_gram4_leftRows.map Grid.ofRows
private theorem box29424_7_gram4_left_eq : splitChild? row29424Orientation.signs box29424_7_gram4_run32 0 0 0 8 (100229743040863) false = box29424_7_gram4_left := by decide +kernel

private def box29424_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram4_run32 0 0 0 8 (100229743040863) true).map Grid.toRows)
private def box29424_7_gram4_right : Option (Grid 12) := box29424_7_gram4_rightRows.map Grid.ofRows
private theorem box29424_7_gram4_right_eq : splitChild? row29424Orientation.signs box29424_7_gram4_run32 0 0 0 8 (100229743040863) true = box29424_7_gram4_right := by decide +kernel

private def box29424_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram4_left.bind (run row29424Orientation.signs 9 0x876476828672764286214280847081408420))).map Grid.toRows)
private def box29424_7_gram5_run0 : Option (Grid 12) := box29424_7_gram5_run0Rows.map Grid.ofRows
private theorem box29424_7_gram5_run0_eq : (box29424_7_gram4_left.bind (run row29424Orientation.signs 9 0x876476828672764286214280847081408420)) = box29424_7_gram5_run0 := by decide +kernel

private theorem box29424_7_gram5_run : box29424_7_gram4_left.bind (run row29424Orientation.signs 9 0x876476828672764286214280847081408420) = box29424_7_gram5_run0 :=
  box29424_7_gram5_run0_eq

def box29424_7_gram5 : Tree 12 := .close 9 0x876476828672764286214280847081408420
private theorem box29424_7_gram5_checked : box29424_7_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram5_run (by decide +kernel)

private def box29424_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram4_right.bind (run row29424Orientation.signs 32 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a750a4a0847082a0517541a470847087405410a18750a4a084a37470825471a051a4708470734081407140a187a08750a4876476827082a0518621a47084708140))).map Grid.toRows)
private def box29424_7_gram6_run0 : Option (Grid 12) := box29424_7_gram6_run0Rows.map Grid.ofRows
private theorem box29424_7_gram6_run0_eq : (box29424_7_gram4_right.bind (run row29424Orientation.signs 32 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a750a4a0847082a0517541a470847087405410a18750a4a084a37470825471a051a4708470734081407140a187a08750a4876476827082a0518621a47084708140)) = box29424_7_gram6_run0 := by decide +kernel

private def box29424_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram6_run0.bind (run row29424Orientation.signs 28 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a7))).map Grid.toRows)
private def box29424_7_gram6_run32 : Option (Grid 12) := box29424_7_gram6_run32Rows.map Grid.ofRows
private theorem box29424_7_gram6_run32_eq : (box29424_7_gram6_run0.bind (run row29424Orientation.signs 28 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a7)) = box29424_7_gram6_run32 := by decide +kernel

private theorem box29424_7_gram6_run : box29424_7_gram4_right.bind (run row29424Orientation.signs 60 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a750a4a0847082a0517541a470847087405410a18750a4a084a37470825471a051a4708470734081407140a187a08750a4876476827082a0518621a47084708140) = box29424_7_gram6_run32 :=
  run_from_eq row29424Orientation.signs 32 28 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a750a4a0847082a0517541a470847087405410a18750a4a084a37470825471a051a4708470734081407140a187a08750a4876476827082a0518621a47084708140 box29424_7_gram6_run0_eq (box29424_7_gram6_run32_eq)

def box29424_7_gram6 : Tree 12 := .close 60 0x84a5a47585a475a35481a470847085407540a3407340814054a887a581a5a48585a450a4a084a05475a3a470847085407540a340541085a750a4a0847082a0517541a470847087405410a18750a4a084a37470825471a051a4708470734081407140a187a08750a4876476827082a0518621a47084708140
private theorem box29424_7_gram6_checked : box29424_7_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram6_run (by decide +kernel)

def box29424_7_gram4 : Tree 12 := .split 63 0x50a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a47050a4a051a470a18754715061a0517140a187a087a186a684617481627062506175417140608461748764a682867270626084768286728621a470764081407140a08760848764a082708286728042862176408140a28760848672847287427642 0 8 (100229743040863) box29424_7_gram5 box29424_7_gram6
private theorem box29424_7_gram4_checked : box29424_7_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram4_run box29424_7_gram4_left_eq box29424_7_gram4_right_eq box29424_7_gram5_checked box29424_7_gram6_checked

def box29424_7_gram2 : Tree 12 := .split 9 0x874087648472806242316021812021748420 2 4 (-138689645219684) box29424_7_gram3 box29424_7_gram4
private theorem box29424_7_gram2_checked : box29424_7_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram2_run box29424_7_gram2_left_eq box29424_7_gram2_right_eq box29424_7_gram3_checked box29424_7_gram4_checked

private def box29424_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram1_right.bind (run row29424Orientation.signs 6 0x806260312170617484627642))).map Grid.toRows)
private def box29424_7_gram7_run0 : Option (Grid 12) := box29424_7_gram7_run0Rows.map Grid.ofRows
private theorem box29424_7_gram7_run0_eq : (box29424_7_gram1_right.bind (run row29424Orientation.signs 6 0x806260312170617484627642)) = box29424_7_gram7_run0 := by decide +kernel

private theorem box29424_7_gram7_run : box29424_7_gram1_right.bind (run row29424Orientation.signs 6 0x806260312170617484627642) = box29424_7_gram7_run0 :=
  box29424_7_gram7_run0_eq

private def box29424_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram7_run0 0 0 0 8 (79566356057094) false).map Grid.toRows)
private def box29424_7_gram7_left : Option (Grid 12) := box29424_7_gram7_leftRows.map Grid.ofRows
private theorem box29424_7_gram7_left_eq : splitChild? row29424Orientation.signs box29424_7_gram7_run0 0 0 0 8 (79566356057094) false = box29424_7_gram7_left := by decide +kernel

private def box29424_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram7_run0 0 0 0 8 (79566356057094) true).map Grid.toRows)
private def box29424_7_gram7_right : Option (Grid 12) := box29424_7_gram7_rightRows.map Grid.ofRows
private theorem box29424_7_gram7_right_eq : splitChild? row29424Orientation.signs box29424_7_gram7_run0 0 0 0 8 (79566356057094) true = box29424_7_gram7_right := by decide +kernel

private def box29424_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram7_left.bind (run row29424Orientation.signs 11 0x31203240423032102186328083408130842083203210))).map Grid.toRows)
private def box29424_7_gram8_run0 : Option (Grid 12) := box29424_7_gram8_run0Rows.map Grid.ofRows
private theorem box29424_7_gram8_run0_eq : (box29424_7_gram7_left.bind (run row29424Orientation.signs 11 0x31203240423032102186328083408130842083203210)) = box29424_7_gram8_run0 := by decide +kernel

private theorem box29424_7_gram8_run : box29424_7_gram7_left.bind (run row29424Orientation.signs 11 0x31203240423032102186328083408130842083203210) = box29424_7_gram8_run0 :=
  box29424_7_gram8_run0_eq

def box29424_7_gram8 : Tree 12 := .close 11 0x31203240423032102186328083408130842083203210
private theorem box29424_7_gram8_checked : box29424_7_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram8_run (by decide +kernel)

private def box29424_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram7_right.bind (run row29424Orientation.signs 6 0x321083702170714070626074))).map Grid.toRows)
private def box29424_7_gram9_run0 : Option (Grid 12) := box29424_7_gram9_run0Rows.map Grid.ofRows
private theorem box29424_7_gram9_run0_eq : (box29424_7_gram7_right.bind (run row29424Orientation.signs 6 0x321083702170714070626074)) = box29424_7_gram9_run0 := by decide +kernel

private theorem box29424_7_gram9_run : box29424_7_gram7_right.bind (run row29424Orientation.signs 6 0x321083702170714070626074) = box29424_7_gram9_run0 :=
  box29424_7_gram9_run0_eq

private def box29424_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram9_run0 0 0 2 4 (-61681340397250) false).map Grid.toRows)
private def box29424_7_gram9_left : Option (Grid 12) := box29424_7_gram9_leftRows.map Grid.ofRows
private theorem box29424_7_gram9_left_eq : splitChild? row29424Orientation.signs box29424_7_gram9_run0 0 0 2 4 (-61681340397250) false = box29424_7_gram9_left := by decide +kernel

private def box29424_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram9_run0 0 0 2 4 (-61681340397250) true).map Grid.toRows)
private def box29424_7_gram9_right : Option (Grid 12) := box29424_7_gram9_rightRows.map Grid.ofRows
private theorem box29424_7_gram9_right_eq : splitChild? row29424Orientation.signs box29424_7_gram9_run0 0 0 2 4 (-61681340397250) true = box29424_7_gram9_right := by decide +kernel

private def box29424_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420))).map Grid.toRows)
private def box29424_7_gram10_run0 : Option (Grid 12) := box29424_7_gram10_run0Rows.map Grid.ofRows
private theorem box29424_7_gram10_run0_eq : (box29424_7_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420)) = box29424_7_gram10_run0 := by decide +kernel

private theorem box29424_7_gram10_run : box29424_7_gram9_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420) = box29424_7_gram10_run0 :=
  box29424_7_gram10_run0_eq

def box29424_7_gram10 : Tree 12 := .close 8 0x31203240324121402130328083408420
private theorem box29424_7_gram10_checked : box29424_7_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram10_run (by decide +kernel)

private def box29424_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29424_7_gram11_run0 : Option (Grid 12) := box29424_7_gram11_run0Rows.map Grid.ofRows
private theorem box29424_7_gram11_run0_eq : (box29424_7_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140)) = box29424_7_gram11_run0 := by decide +kernel

private theorem box29424_7_gram11_run : box29424_7_gram9_right.bind (run row29424Orientation.signs 3 0x432132402140) = box29424_7_gram11_run0 :=
  box29424_7_gram11_run0_eq

def box29424_7_gram11 : Tree 12 := .close 3 0x432132402140
private theorem box29424_7_gram11_checked : box29424_7_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram11_run (by decide +kernel)

def box29424_7_gram9 : Tree 12 := .split 6 0x321083702170714070626074 2 4 (-61681340397250) box29424_7_gram10 box29424_7_gram11
private theorem box29424_7_gram9_checked : box29424_7_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram9_run box29424_7_gram9_left_eq box29424_7_gram9_right_eq box29424_7_gram10_checked box29424_7_gram11_checked

def box29424_7_gram7 : Tree 12 := .split 6 0x806260312170617484627642 0 8 (79566356057094) box29424_7_gram8 box29424_7_gram9
private theorem box29424_7_gram7_checked : box29424_7_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram7_run box29424_7_gram7_left_eq box29424_7_gram7_right_eq box29424_7_gram8_checked box29424_7_gram9_checked

def box29424_7_gram1 : Tree 12 := .split 2 0x76408720 2 4 (-102216079321719) box29424_7_gram2 box29424_7_gram7
theorem box29424_7_gram1_checked : box29424_7_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram1_run box29424_7_gram1_left_eq box29424_7_gram1_right_eq box29424_7_gram2_checked box29424_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

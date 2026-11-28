module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
private def box34500_8_start : Option (Grid 11) := box34500_8_startRows.map Grid.ofRows
private theorem box34500_8_start_eq : (some (angleStart row34500Pattern row34500Cuts (197656654458315, 198086519524310))) = box34500_8_start := by decide +kernel

private def box34500_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_start.bind (run row34500Orientation.signs 5 0x3210a165549391539043))).map Grid.toRows)
private def box34500_8_gram0_run0 : Option (Grid 11) := box34500_8_gram0_run0Rows.map Grid.ofRows
private theorem box34500_8_gram0_run0_eq : (box34500_8_start.bind (run row34500Orientation.signs 5 0x3210a165549391539043)) = box34500_8_gram0_run0 := by decide +kernel

private theorem box34500_8_gram0_run : box34500_8_start.bind (run row34500Orientation.signs 5 0x3210a165549391539043) = box34500_8_gram0_run0 :=
  box34500_8_gram0_run0_eq

private def box34500_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram0_run0 0 0 0 7 (97103733158908) false).map Grid.toRows)
private def box34500_8_gram0_left : Option (Grid 11) := box34500_8_gram0_leftRows.map Grid.ofRows
private theorem box34500_8_gram0_left_eq : splitChild? row34500Orientation.signs box34500_8_gram0_run0 0 0 0 7 (97103733158908) false = box34500_8_gram0_left := by decide +kernel

private def box34500_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram0_run0 0 0 0 7 (97103733158908) true).map Grid.toRows)
private def box34500_8_gram0_right : Option (Grid 11) := box34500_8_gram0_rightRows.map Grid.ofRows
private theorem box34500_8_gram0_right_eq : splitChild? row34500Orientation.signs box34500_8_gram0_run0 0 0 0 7 (97103733158908) true = box34500_8_gram0_right := by decide +kernel

private def box34500_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_8_gram1_run0 : Option (Grid 11) := box34500_8_gram1_run0Rows.map Grid.ofRows
private theorem box34500_8_gram1_run0_eq : (box34500_8_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_8_gram1_run0 := by decide +kernel

private theorem box34500_8_gram1_run : box34500_8_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_8_gram1_run0 :=
  box34500_8_gram1_run0_eq

private def box34500_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram1_run0 0 0 4 7 (-97103733158908) false).map Grid.toRows)
private def box34500_8_gram1_left : Option (Grid 11) := box34500_8_gram1_leftRows.map Grid.ofRows
private theorem box34500_8_gram1_left_eq : splitChild? row34500Orientation.signs box34500_8_gram1_run0 0 0 4 7 (-97103733158908) false = box34500_8_gram1_left := by decide +kernel

private def box34500_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram1_run0 0 0 4 7 (-97103733158908) true).map Grid.toRows)
private def box34500_8_gram1_right : Option (Grid 11) := box34500_8_gram1_rightRows.map Grid.ofRows
private theorem box34500_8_gram1_right_eq : splitChild? row34500Orientation.signs box34500_8_gram1_run0 0 0 4 7 (-97103733158908) true = box34500_8_gram1_right := by decide +kernel

private def box34500_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340))).map Grid.toRows)
private def box34500_8_gram2_run0 : Option (Grid 11) := box34500_8_gram2_run0Rows.map Grid.ofRows
private theorem box34500_8_gram2_run0_eq : (box34500_8_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340)) = box34500_8_gram2_run0 := by decide +kernel

private theorem box34500_8_gram2_run : box34500_8_gram1_left.bind (run row34500Orientation.signs 5 0x70949053507375937340) = box34500_8_gram2_run0 :=
  box34500_8_gram2_run0_eq

def box34500_8_gram2 : Tree 11 := .close 5 0x70949053507375937340
private theorem box34500_8_gram2_checked : box34500_8_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram2_run (by decide +kernel)

private theorem box34500_8_gram3_run : box34500_8_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram1_right

private def box34500_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram1_right 0 0 0 7 (46612339976207) false).map Grid.toRows)
private def box34500_8_gram3_left : Option (Grid 11) := box34500_8_gram3_leftRows.map Grid.ofRows
private theorem box34500_8_gram3_left_eq : splitChild? row34500Orientation.signs box34500_8_gram1_right 0 0 0 7 (46612339976207) false = box34500_8_gram3_left := by decide +kernel

private def box34500_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram1_right 0 0 0 7 (46612339976207) true).map Grid.toRows)
private def box34500_8_gram3_right : Option (Grid 11) := box34500_8_gram3_rightRows.map Grid.ofRows
private theorem box34500_8_gram3_right_eq : splitChild? row34500Orientation.signs box34500_8_gram1_right 0 0 0 7 (46612339976207) true = box34500_8_gram3_right := by decide +kernel

private def box34500_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram3_left.bind (run row34500Orientation.signs 8 0x9372327073409230732032109087804374908470927021309087807332707340))).map Grid.toRows)
private def box34500_8_gram4_run0 : Option (Grid 11) := box34500_8_gram4_run0Rows.map Grid.ofRows
private theorem box34500_8_gram4_run0_eq : (box34500_8_gram3_left.bind (run row34500Orientation.signs 8 0x9372327073409230732032109087804374908470927021309087807332707340)) = box34500_8_gram4_run0 := by decide +kernel

private def box34500_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram4_run0.bind (run row34500Orientation.signs 8 0x93723270734092307320321090878043))).map Grid.toRows)
private def box34500_8_gram4_run8 : Option (Grid 11) := box34500_8_gram4_run8Rows.map Grid.ofRows
private theorem box34500_8_gram4_run8_eq : (box34500_8_gram4_run0.bind (run row34500Orientation.signs 8 0x93723270734092307320321090878043)) = box34500_8_gram4_run8 := by decide +kernel

private theorem box34500_8_gram4_run : box34500_8_gram3_left.bind (run row34500Orientation.signs 16 0x9372327073409230732032109087804374908470927021309087807332707340) = box34500_8_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 8 0x9372327073409230732032109087804374908470927021309087807332707340 box34500_8_gram4_run0_eq (box34500_8_gram4_run8_eq)

def box34500_8_gram4 : Tree 11 := .close 16 0x9372327073409230732032109087804374908470927021309087807332707340
private theorem box34500_8_gram4_checked : box34500_8_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram4_run (by decide +kernel)

private def box34500_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130))).map Grid.toRows)
private def box34500_8_gram5_run0 : Option (Grid 11) := box34500_8_gram5_run0Rows.map Grid.ofRows
private theorem box34500_8_gram5_run0_eq : (box34500_8_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130)) = box34500_8_gram5_run0 := by decide +kernel

private theorem box34500_8_gram5_run : box34500_8_gram3_right.bind (run row34500Orientation.signs 5 0x32102130327073407130) = box34500_8_gram5_run0 :=
  box34500_8_gram5_run0_eq

private def box34500_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram5_run0 0 0 4 7 (-46612339976207) false).map Grid.toRows)
private def box34500_8_gram5_left : Option (Grid 11) := box34500_8_gram5_leftRows.map Grid.ofRows
private theorem box34500_8_gram5_left_eq : splitChild? row34500Orientation.signs box34500_8_gram5_run0 0 0 4 7 (-46612339976207) false = box34500_8_gram5_left := by decide +kernel

private def box34500_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram5_run0 0 0 4 7 (-46612339976207) true).map Grid.toRows)
private def box34500_8_gram5_right : Option (Grid 11) := box34500_8_gram5_rightRows.map Grid.ofRows
private theorem box34500_8_gram5_right_eq : splitChild? row34500Orientation.signs box34500_8_gram5_run0 0 0 4 7 (-46612339976207) true = box34500_8_gram5_right := by decide +kernel

private def box34500_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram5_left.bind (run row34500Orientation.signs 4 0x7410719470947140))).map Grid.toRows)
private def box34500_8_gram6_run0 : Option (Grid 11) := box34500_8_gram6_run0Rows.map Grid.ofRows
private theorem box34500_8_gram6_run0_eq : (box34500_8_gram5_left.bind (run row34500Orientation.signs 4 0x7410719470947140)) = box34500_8_gram6_run0 := by decide +kernel

private theorem box34500_8_gram6_run : box34500_8_gram5_left.bind (run row34500Orientation.signs 4 0x7410719470947140) = box34500_8_gram6_run0 :=
  box34500_8_gram6_run0_eq

def box34500_8_gram6 : Tree 11 := .close 4 0x7410719470947140
private theorem box34500_8_gram6_checked : box34500_8_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram6_run (by decide +kernel)

private def box34500_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021749092809870827093409140913021305210321050938043907284702130927480438471804184704270327073407140))).map Grid.toRows)
private def box34500_8_gram7_run0 : Option (Grid 11) := box34500_8_gram7_run0Rows.map Grid.ofRows
private theorem box34500_8_gram7_run0_eq : (box34500_8_gram5_right.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021749092809870827093409140913021305210321050938043907284702130927480438471804184704270327073407140)) = box34500_8_gram7_run0 := by decide +kernel

private def box34500_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a98560748593829352938093928390729832762160217490928098708270934091409130213052103210509380439072847021309274))).map Grid.toRows)
private def box34500_8_gram7_run8 : Option (Grid 11) := box34500_8_gram7_run8Rows.map Grid.ofRows
private theorem box34500_8_gram7_run8_eq : (box34500_8_gram7_run0.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a98560748593829352938093928390729832762160217490928098708270934091409130213052103210509380439072847021309274)) = box34500_8_gram7_run8 := by decide +kernel

private def box34500_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a985607485938293529380939283907298327621602174909280987082709340914091302130))).map Grid.toRows)
private def box34500_8_gram7_run16 : Option (Grid 11) := box34500_8_gram7_run16Rows.map Grid.ofRows
private theorem box34500_8_gram7_run16_eq : (box34500_8_gram7_run8.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a985607485938293529380939283907298327621602174909280987082709340914091302130)) = box34500_8_gram7_run16 := by decide +kernel

private def box34500_8_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021))).map Grid.toRows)
private def box34500_8_gram7_run24 : Option (Grid 11) := box34500_8_gram7_run24Rows.map Grid.ofRows
private theorem box34500_8_gram7_run24_eq : (box34500_8_gram7_run16.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021)) = box34500_8_gram7_run24 := by decide +kernel

private def box34500_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a98560748593))).map Grid.toRows)
private def box34500_8_gram7_run32 : Option (Grid 11) := box34500_8_gram7_run32Rows.map Grid.ofRows
private theorem box34500_8_gram7_run32_eq : (box34500_8_gram7_run24.bind (run row34500Orientation.signs 8 0xa261a2512180a1606140a098a087a195a98560748593)) = box34500_8_gram7_run32 := by decide +kernel

private def box34500_8_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram7_run32.bind (run row34500Orientation.signs 3 0xa261a2512180))).map Grid.toRows)
private def box34500_8_gram7_run40 : Option (Grid 11) := box34500_8_gram7_run40Rows.map Grid.ofRows
private theorem box34500_8_gram7_run40_eq : (box34500_8_gram7_run32.bind (run row34500Orientation.signs 3 0xa261a2512180)) = box34500_8_gram7_run40 := by decide +kernel

private theorem box34500_8_gram7_run : box34500_8_gram5_right.bind (run row34500Orientation.signs 43 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021749092809870827093409140913021305210321050938043907284702130927480438471804184704270327073407140) = box34500_8_gram7_run40 :=
  run_from_eq row34500Orientation.signs 8 35 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021749092809870827093409140913021305210321050938043907284702130927480438471804184704270327073407140 box34500_8_gram7_run0_eq (run_from_eq row34500Orientation.signs 8 27 0xa261a2512180a1606140a098a087a195a98560748593829352938093928390729832762160217490928098708270934091409130213052103210509380439072847021309274 box34500_8_gram7_run8_eq (run_from_eq row34500Orientation.signs 8 19 0xa261a2512180a1606140a098a087a195a985607485938293529380939283907298327621602174909280987082709340914091302130 box34500_8_gram7_run16_eq (run_from_eq row34500Orientation.signs 8 11 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021 box34500_8_gram7_run24_eq (run_from_eq row34500Orientation.signs 8 3 0xa261a2512180a1606140a098a087a195a98560748593 box34500_8_gram7_run32_eq (box34500_8_gram7_run40_eq)))))

def box34500_8_gram7 : Tree 11 := .close 43 0xa261a2512180a1606140a098a087a195a9856074859382935293809392839072983276216021749092809870827093409140913021305210321050938043907284702130927480438471804184704270327073407140
private theorem box34500_8_gram7_checked : box34500_8_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram7_run (by decide +kernel)

def box34500_8_gram5 : Tree 11 := .split 5 0x32102130327073407130 4 7 (-46612339976207) box34500_8_gram6 box34500_8_gram7
private theorem box34500_8_gram5_checked : box34500_8_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram5_run box34500_8_gram5_left_eq box34500_8_gram5_right_eq box34500_8_gram6_checked box34500_8_gram7_checked

def box34500_8_gram3 : Tree 11 := .split 0 0x0 0 7 (46612339976207) box34500_8_gram4 box34500_8_gram5
private theorem box34500_8_gram3_checked : box34500_8_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram3_run box34500_8_gram3_left_eq box34500_8_gram3_right_eq box34500_8_gram4_checked box34500_8_gram5_checked

def box34500_8_gram1 : Tree 11 := .split 1 0x9072 4 7 (-97103733158908) box34500_8_gram2 box34500_8_gram3
private theorem box34500_8_gram1_checked : box34500_8_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_8_gram1_run box34500_8_gram1_left_eq box34500_8_gram1_right_eq box34500_8_gram2_checked box34500_8_gram3_checked

private theorem box34500_8_gram8_run : box34500_8_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram0_right

private def box34500_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram0_right 0 0 4 7 (-97103733158908) false).map Grid.toRows)
private def box34500_8_gram8_left : Option (Grid 11) := box34500_8_gram8_leftRows.map Grid.ofRows
private theorem box34500_8_gram8_left_eq : splitChild? row34500Orientation.signs box34500_8_gram0_right 0 0 4 7 (-97103733158908) false = box34500_8_gram8_left := by decide +kernel

private def box34500_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram0_right 0 0 4 7 (-97103733158908) true).map Grid.toRows)
private def box34500_8_gram8_right : Option (Grid 11) := box34500_8_gram8_rightRows.map Grid.ofRows
private theorem box34500_8_gram8_right_eq : splitChild? row34500Orientation.signs box34500_8_gram0_right 0 0 4 7 (-97103733158908) true = box34500_8_gram8_right := by decide +kernel

private theorem box34500_8_gram9_run : box34500_8_gram8_left.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram8_left :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram8_left

private def box34500_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram8_left 0 0 0 7 (147595126341609) false).map Grid.toRows)
private def box34500_8_gram9_left : Option (Grid 11) := box34500_8_gram9_leftRows.map Grid.ofRows
private theorem box34500_8_gram9_left_eq : splitChild? row34500Orientation.signs box34500_8_gram8_left 0 0 0 7 (147595126341609) false = box34500_8_gram9_left := by decide +kernel

private def box34500_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram8_left 0 0 0 7 (147595126341609) true).map Grid.toRows)
private def box34500_8_gram9_right : Option (Grid 11) := box34500_8_gram9_rightRows.map Grid.ofRows
private theorem box34500_8_gram9_right_eq : splitChild? row34500Orientation.signs box34500_8_gram8_left 0 0 0 7 (147595126341609) true = box34500_8_gram9_right := by decide +kernel

private theorem box34500_8_gram10_run : box34500_8_gram9_left.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram9_left :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram9_left

private def box34500_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram9_left 0 0 4 7 (-147595126341609) false).map Grid.toRows)
private def box34500_8_gram10_left : Option (Grid 11) := box34500_8_gram10_leftRows.map Grid.ofRows
private theorem box34500_8_gram10_left_eq : splitChild? row34500Orientation.signs box34500_8_gram9_left 0 0 4 7 (-147595126341609) false = box34500_8_gram10_left := by decide +kernel

private def box34500_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram9_left 0 0 4 7 (-147595126341609) true).map Grid.toRows)
private def box34500_8_gram10_right : Option (Grid 11) := box34500_8_gram10_rightRows.map Grid.ofRows
private theorem box34500_8_gram10_right_eq : splitChild? row34500Orientation.signs box34500_8_gram9_left 0 0 4 7 (-147595126341609) true = box34500_8_gram10_right := by decide +kernel

private def box34500_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram10_left.bind (run row34500Orientation.signs 8 0x709490749073749090879875709485415497908798758475759380737340))).map Grid.toRows)
private def box34500_8_gram11_run0 : Option (Grid 11) := box34500_8_gram11_run0Rows.map Grid.ofRows
private theorem box34500_8_gram11_run0_eq : (box34500_8_gram10_left.bind (run row34500Orientation.signs 8 0x709490749073749090879875709485415497908798758475759380737340)) = box34500_8_gram11_run0 := by decide +kernel

private def box34500_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram11_run0.bind (run row34500Orientation.signs 7 0x7094907490737490908798757094))).map Grid.toRows)
private def box34500_8_gram11_run8 : Option (Grid 11) := box34500_8_gram11_run8Rows.map Grid.ofRows
private theorem box34500_8_gram11_run8_eq : (box34500_8_gram11_run0.bind (run row34500Orientation.signs 7 0x7094907490737490908798757094)) = box34500_8_gram11_run8 := by decide +kernel

private theorem box34500_8_gram11_run : box34500_8_gram10_left.bind (run row34500Orientation.signs 15 0x709490749073749090879875709485415497908798758475759380737340) = box34500_8_gram11_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x709490749073749090879875709485415497908798758475759380737340 box34500_8_gram11_run0_eq (box34500_8_gram11_run8_eq)

def box34500_8_gram11 : Tree 11 := .close 15 0x709490749073749090879875709485415497908798758475759380737340
private theorem box34500_8_gram11_checked : box34500_8_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram11_run (by decide +kernel)

private def box34500_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram10_right.bind (run row34500Orientation.signs 4 0x9072924090744270))).map Grid.toRows)
private def box34500_8_gram12_run0 : Option (Grid 11) := box34500_8_gram12_run0Rows.map Grid.ofRows
private theorem box34500_8_gram12_run0_eq : (box34500_8_gram10_right.bind (run row34500Orientation.signs 4 0x9072924090744270)) = box34500_8_gram12_run0 := by decide +kernel

private theorem box34500_8_gram12_run : box34500_8_gram10_right.bind (run row34500Orientation.signs 4 0x9072924090744270) = box34500_8_gram12_run0 :=
  box34500_8_gram12_run0_eq

def box34500_8_gram12 : Tree 11 := .close 4 0x9072924090744270
private theorem box34500_8_gram12_checked : box34500_8_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram12_run (by decide +kernel)

def box34500_8_gram10 : Tree 11 := .split 0 0x0 4 7 (-147595126341609) box34500_8_gram11 box34500_8_gram12
private theorem box34500_8_gram10_checked : box34500_8_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box34500_8_gram10_run box34500_8_gram10_left_eq box34500_8_gram10_right_eq box34500_8_gram11_checked box34500_8_gram12_checked

private def box34500_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram9_right.bind (run row34500Orientation.signs 4 0x2130327073407320))).map Grid.toRows)
private def box34500_8_gram13_run0 : Option (Grid 11) := box34500_8_gram13_run0Rows.map Grid.ofRows
private theorem box34500_8_gram13_run0_eq : (box34500_8_gram9_right.bind (run row34500Orientation.signs 4 0x2130327073407320)) = box34500_8_gram13_run0 := by decide +kernel

private theorem box34500_8_gram13_run : box34500_8_gram9_right.bind (run row34500Orientation.signs 4 0x2130327073407320) = box34500_8_gram13_run0 :=
  box34500_8_gram13_run0_eq

private def box34500_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram13_run0 0 0 4 7 (-147595126341609) false).map Grid.toRows)
private def box34500_8_gram13_left : Option (Grid 11) := box34500_8_gram13_leftRows.map Grid.ofRows
private theorem box34500_8_gram13_left_eq : splitChild? row34500Orientation.signs box34500_8_gram13_run0 0 0 4 7 (-147595126341609) false = box34500_8_gram13_left := by decide +kernel

private def box34500_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram13_run0 0 0 4 7 (-147595126341609) true).map Grid.toRows)
private def box34500_8_gram13_right : Option (Grid 11) := box34500_8_gram13_rightRows.map Grid.ofRows
private theorem box34500_8_gram13_right_eq : splitChild? row34500Orientation.signs box34500_8_gram13_run0 0 0 4 7 (-147595126341609) true = box34500_8_gram13_right := by decide +kernel

private def box34500_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram13_left.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a97584757593807360728541827032705497847576947394759380737340))).map Grid.toRows)
private def box34500_8_gram14_run0 : Option (Grid 11) := box34500_8_gram14_run0Rows.map Grid.ofRows
private theorem box34500_8_gram14_run0_eq : (box34500_8_gram13_left.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a97584757593807360728541827032705497847576947394759380737340)) = box34500_8_gram14_run0 := by decide +kernel

private def box34500_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run0.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a975847575938073607285418270))).map Grid.toRows)
private def box34500_8_gram14_run8 : Option (Grid 11) := box34500_8_gram14_run8Rows.map Grid.ofRows
private theorem box34500_8_gram14_run8_eq : (box34500_8_gram14_run0.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a975847575938073607285418270)) = box34500_8_gram14_run8 := by decide +kernel

private def box34500_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run8.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a19571849832913284718271213032102196719471849273607291329640614021307620321021969273925360729640614076209087987552736072854176205497))).map Grid.toRows)
private def box34500_8_gram14_run16 : Option (Grid 11) := box34500_8_gram14_run16Rows.map Grid.ofRows
private theorem box34500_8_gram14_run16_eq : (box34500_8_gram14_run8.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a19571849832913284718271213032102196719471849273607291329640614021307620321021969273925360729640614076209087987552736072854176205497)) = box34500_8_gram14_run16 := by decide +kernel

private def box34500_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run16.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140))).map Grid.toRows)
private def box34500_8_gram14_run24 : Option (Grid 11) := box34500_8_gram14_run24Rows.map Grid.ofRows
private theorem box34500_8_gram14_run24_eq : (box34500_8_gram14_run16.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140)) = box34500_8_gram14_run24 := by decide +kernel

private def box34500_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run24.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a1957184983291328471827121303210219671947184927360729132964061402130))).map Grid.toRows)
private def box34500_8_gram14_run32 : Option (Grid 11) := box34500_8_gram14_run32Rows.map Grid.ofRows
private theorem box34500_8_gram14_run32_eq : (box34500_8_gram14_run24.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a1957184983291328471827121303210219671947184927360729132964061402130)) = box34500_8_gram14_run32 := by decide +kernel

private def box34500_8_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run32.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a19571849832913284718271213032102196))).map Grid.toRows)
private def box34500_8_gram14_run40 : Option (Grid 11) := box34500_8_gram14_run40Rows.map Grid.ofRows
private theorem box34500_8_gram14_run40_eq : (box34500_8_gram14_run32.bind (run row34500Orientation.signs 8 0x81a6a1757184a78186408497a19571849832913284718271213032102196)) = box34500_8_gram14_run40 := by decide +kernel

private def box34500_8_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram14_run40.bind (run row34500Orientation.signs 7 0x81a6a1757184a78186408497a195))).map Grid.toRows)
private def box34500_8_gram14_run48 : Option (Grid 11) := box34500_8_gram14_run48Rows.map Grid.ofRows
private theorem box34500_8_gram14_run48_eq : (box34500_8_gram14_run40.bind (run row34500Orientation.signs 7 0x81a6a1757184a78186408497a195)) = box34500_8_gram14_run48 := by decide +kernel

private theorem box34500_8_gram14_run : box34500_8_gram13_left.bind (run row34500Orientation.signs 55 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a97584757593807360728541827032705497847576947394759380737340) = box34500_8_gram14_run48 :=
  run_from_eq row34500Orientation.signs 8 47 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a97584757593807360728541827032705497847576947394759380737340 box34500_8_gram14_run0_eq (run_from_eq row34500Orientation.signs 8 39 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a975847575938073607285418270 box34500_8_gram14_run8_eq (run_from_eq row34500Orientation.signs 8 31 0x81a6a1757184a78186408497a19571849832913284718271213032102196719471849273607291329640614021307620321021969273925360729640614076209087987552736072854176205497 box34500_8_gram14_run16_eq (run_from_eq row34500Orientation.signs 8 23 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140 box34500_8_gram14_run24_eq (run_from_eq row34500Orientation.signs 8 15 0x81a6a1757184a78186408497a1957184983291328471827121303210219671947184927360729132964061402130 box34500_8_gram14_run32_eq (run_from_eq row34500Orientation.signs 8 7 0x81a6a1757184a78186408497a19571849832913284718271213032102196 box34500_8_gram14_run40_eq (box34500_8_gram14_run48_eq))))))

def box34500_8_gram14 : Tree 11 := .close 55 0x81a6a1757184a78186408497a195718498329132847182712130321021967194718492736072913296406140213076203210219692739253607296406140762090879875527360728541762054975287a97584757593807360728541827032705497847576947394759380737340
private theorem box34500_8_gram14_checked : box34500_8_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram14_run (by decide +kernel)

private def box34500_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram13_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_8_gram15_run0 : Option (Grid 11) := box34500_8_gram15_run0Rows.map Grid.ofRows
private theorem box34500_8_gram15_run0_eq : (box34500_8_gram13_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_8_gram15_run0 := by decide +kernel

private theorem box34500_8_gram15_run : box34500_8_gram13_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_8_gram15_run0 :=
  box34500_8_gram15_run0_eq

private def box34500_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram15_run0 0 0 0 7 (172840822932959) false).map Grid.toRows)
private def box34500_8_gram15_left : Option (Grid 11) := box34500_8_gram15_leftRows.map Grid.ofRows
private theorem box34500_8_gram15_left_eq : splitChild? row34500Orientation.signs box34500_8_gram15_run0 0 0 0 7 (172840822932959) false = box34500_8_gram15_left := by decide +kernel

private def box34500_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram15_run0 0 0 0 7 (172840822932959) true).map Grid.toRows)
private def box34500_8_gram15_right : Option (Grid 11) := box34500_8_gram15_rightRows.map Grid.ofRows
private theorem box34500_8_gram15_right_eq : splitChild? row34500Orientation.signs box34500_8_gram15_run0 0 0 0 7 (172840822932959) true = box34500_8_gram15_right := by decide +kernel

private def box34500_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram15_left.bind (run row34500Orientation.signs 8 0xa781a7617621a17571949154a78154715461a1656571762121307593764242703270734071407130))).map Grid.toRows)
private def box34500_8_gram16_run0 : Option (Grid 11) := box34500_8_gram16_run0Rows.map Grid.ofRows
private theorem box34500_8_gram16_run0_eq : (box34500_8_gram15_left.bind (run row34500Orientation.signs 8 0xa781a7617621a17571949154a78154715461a1656571762121307593764242703270734071407130)) = box34500_8_gram16_run0 := by decide +kernel

private def box34500_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram16_run0.bind (run row34500Orientation.signs 8 0xa781a7617621a17571949154a78154715461a16565717621))).map Grid.toRows)
private def box34500_8_gram16_run8 : Option (Grid 11) := box34500_8_gram16_run8Rows.map Grid.ofRows
private theorem box34500_8_gram16_run8_eq : (box34500_8_gram16_run0.bind (run row34500Orientation.signs 8 0xa781a7617621a17571949154a78154715461a16565717621)) = box34500_8_gram16_run8 := by decide +kernel

private def box34500_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram16_run8.bind (run row34500Orientation.signs 4 0xa781a7617621a175))).map Grid.toRows)
private def box34500_8_gram16_run16 : Option (Grid 11) := box34500_8_gram16_run16Rows.map Grid.ofRows
private theorem box34500_8_gram16_run16_eq : (box34500_8_gram16_run8.bind (run row34500Orientation.signs 4 0xa781a7617621a175)) = box34500_8_gram16_run16 := by decide +kernel

private theorem box34500_8_gram16_run : box34500_8_gram15_left.bind (run row34500Orientation.signs 20 0xa781a7617621a17571949154a78154715461a1656571762121307593764242703270734071407130) = box34500_8_gram16_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0xa781a7617621a17571949154a78154715461a1656571762121307593764242703270734071407130 box34500_8_gram16_run0_eq (run_from_eq row34500Orientation.signs 8 4 0xa781a7617621a17571949154a78154715461a16565717621 box34500_8_gram16_run8_eq (box34500_8_gram16_run16_eq))

def box34500_8_gram16 : Tree 11 := .close 20 0xa781a7617621a17571949154a78154715461a1656571762121307593764242703270734071407130
private theorem box34500_8_gram16_checked : box34500_8_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram16_run (by decide +kernel)

private def box34500_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram15_right.bind (run row34500Orientation.signs 6 0x927442707130423132707320))).map Grid.toRows)
private def box34500_8_gram17_run0 : Option (Grid 11) := box34500_8_gram17_run0Rows.map Grid.ofRows
private theorem box34500_8_gram17_run0_eq : (box34500_8_gram15_right.bind (run row34500Orientation.signs 6 0x927442707130423132707320)) = box34500_8_gram17_run0 := by decide +kernel

private theorem box34500_8_gram17_run : box34500_8_gram15_right.bind (run row34500Orientation.signs 6 0x927442707130423132707320) = box34500_8_gram17_run0 :=
  box34500_8_gram17_run0_eq

private def box34500_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram17_run0 0 0 4 7 (-122349429750259) false).map Grid.toRows)
private def box34500_8_gram17_left : Option (Grid 11) := box34500_8_gram17_leftRows.map Grid.ofRows
private theorem box34500_8_gram17_left_eq : splitChild? row34500Orientation.signs box34500_8_gram17_run0 0 0 4 7 (-122349429750259) false = box34500_8_gram17_left := by decide +kernel

private def box34500_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram17_run0 0 0 4 7 (-122349429750259) true).map Grid.toRows)
private def box34500_8_gram17_right : Option (Grid 11) := box34500_8_gram17_rightRows.map Grid.ofRows
private theorem box34500_8_gram17_right_eq : splitChild? row34500Orientation.signs box34500_8_gram17_run0 0 0 4 7 (-122349429750259) true = box34500_8_gram17_right := by decide +kernel

private def box34500_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram17_left.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818671857165717621a195719491749132714071302130a9757593927332707340))).map Grid.toRows)
private def box34500_8_gram18_run0 : Option (Grid 11) := box34500_8_gram18_run0Rows.map Grid.ofRows
private theorem box34500_8_gram18_run0_eq : (box34500_8_gram17_left.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818671857165717621a195719491749132714071302130a9757593927332707340)) = box34500_8_gram18_run0 := by decide +kernel

private def box34500_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram18_run0.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818671857165717621a195719491749132))).map Grid.toRows)
private def box34500_8_gram18_run8 : Option (Grid 11) := box34500_8_gram18_run8Rows.map Grid.ofRows
private theorem box34500_8_gram18_run8_eq : (box34500_8_gram18_run0.bind (run row34500Orientation.signs 8 0xa18686a5a175a7818671857165717621a195719491749132)) = box34500_8_gram18_run8 := by decide +kernel

private def box34500_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram18_run8.bind (run row34500Orientation.signs 4 0xa18686a5a175a781))).map Grid.toRows)
private def box34500_8_gram18_run16 : Option (Grid 11) := box34500_8_gram18_run16Rows.map Grid.ofRows
private theorem box34500_8_gram18_run16_eq : (box34500_8_gram18_run8.bind (run row34500Orientation.signs 4 0xa18686a5a175a781)) = box34500_8_gram18_run16 := by decide +kernel

private theorem box34500_8_gram18_run : box34500_8_gram17_left.bind (run row34500Orientation.signs 20 0xa18686a5a175a7818671857165717621a195719491749132714071302130a9757593927332707340) = box34500_8_gram18_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0xa18686a5a175a7818671857165717621a195719491749132714071302130a9757593927332707340 box34500_8_gram18_run0_eq (run_from_eq row34500Orientation.signs 8 4 0xa18686a5a175a7818671857165717621a195719491749132 box34500_8_gram18_run8_eq (box34500_8_gram18_run16_eq))

def box34500_8_gram18 : Tree 11 := .close 20 0xa18686a5a175a7818671857165717621a195719491749132714071302130a9757593927332707340
private theorem box34500_8_gram18_checked : box34500_8_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram18_run (by decide +kernel)

private def box34500_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram17_right.bind (run row34500Orientation.signs 8 0x65a885a686a5867185716571762171947593213091767594967476424270327073407140))).map Grid.toRows)
private def box34500_8_gram19_run0 : Option (Grid 11) := box34500_8_gram19_run0Rows.map Grid.ofRows
private theorem box34500_8_gram19_run0_eq : (box34500_8_gram17_right.bind (run row34500Orientation.signs 8 0x65a885a686a5867185716571762171947593213091767594967476424270327073407140)) = box34500_8_gram19_run0 := by decide +kernel

private def box34500_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram19_run0.bind (run row34500Orientation.signs 8 0x65a885a686a58671857165717621719475932130))).map Grid.toRows)
private def box34500_8_gram19_run8 : Option (Grid 11) := box34500_8_gram19_run8Rows.map Grid.ofRows
private theorem box34500_8_gram19_run8_eq : (box34500_8_gram19_run0.bind (run row34500Orientation.signs 8 0x65a885a686a58671857165717621719475932130)) = box34500_8_gram19_run8 := by decide +kernel

private def box34500_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram19_run8.bind (run row34500Orientation.signs 2 0x65a885a6))).map Grid.toRows)
private def box34500_8_gram19_run16 : Option (Grid 11) := box34500_8_gram19_run16Rows.map Grid.ofRows
private theorem box34500_8_gram19_run16_eq : (box34500_8_gram19_run8.bind (run row34500Orientation.signs 2 0x65a885a6)) = box34500_8_gram19_run16 := by decide +kernel

private theorem box34500_8_gram19_run : box34500_8_gram17_right.bind (run row34500Orientation.signs 18 0x65a885a686a5867185716571762171947593213091767594967476424270327073407140) = box34500_8_gram19_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0x65a885a686a5867185716571762171947593213091767594967476424270327073407140 box34500_8_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 2 0x65a885a686a58671857165717621719475932130 box34500_8_gram19_run8_eq (box34500_8_gram19_run16_eq))

def box34500_8_gram19 : Tree 11 := .close 18 0x65a885a686a5867185716571762171947593213091767594967476424270327073407140
private theorem box34500_8_gram19_checked : box34500_8_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram19_run (by decide +kernel)

def box34500_8_gram17 : Tree 11 := .split 6 0x927442707130423132707320 4 7 (-122349429750259) box34500_8_gram18 box34500_8_gram19
private theorem box34500_8_gram17_checked : box34500_8_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram17_run box34500_8_gram17_left_eq box34500_8_gram17_right_eq box34500_8_gram18_checked box34500_8_gram19_checked

def box34500_8_gram15 : Tree 11 := .split 2 0x75947194 0 7 (172840822932959) box34500_8_gram16 box34500_8_gram17
private theorem box34500_8_gram15_checked : box34500_8_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram15_run box34500_8_gram15_left_eq box34500_8_gram15_right_eq box34500_8_gram16_checked box34500_8_gram17_checked

def box34500_8_gram13 : Tree 11 := .split 4 0x2130327073407320 4 7 (-147595126341609) box34500_8_gram14 box34500_8_gram15
private theorem box34500_8_gram13_checked : box34500_8_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram13_run box34500_8_gram13_left_eq box34500_8_gram13_right_eq box34500_8_gram14_checked box34500_8_gram15_checked

def box34500_8_gram9 : Tree 11 := .split 0 0x0 0 7 (147595126341609) box34500_8_gram10 box34500_8_gram13
private theorem box34500_8_gram9_checked : box34500_8_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box34500_8_gram9_run box34500_8_gram9_left_eq box34500_8_gram9_right_eq box34500_8_gram10_checked box34500_8_gram13_checked

private theorem box34500_8_gram20_run : box34500_8_gram8_right.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram8_right :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram8_right

private def box34500_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram8_right 0 0 0 7 (147595126341609) false).map Grid.toRows)
private def box34500_8_gram20_left : Option (Grid 11) := box34500_8_gram20_leftRows.map Grid.ofRows
private theorem box34500_8_gram20_left_eq : splitChild? row34500Orientation.signs box34500_8_gram8_right 0 0 0 7 (147595126341609) false = box34500_8_gram20_left := by decide +kernel

private def box34500_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram8_right 0 0 0 7 (147595126341609) true).map Grid.toRows)
private def box34500_8_gram20_right : Option (Grid 11) := box34500_8_gram20_rightRows.map Grid.ofRows
private theorem box34500_8_gram20_right_eq : splitChild? row34500Orientation.signs box34500_8_gram8_right 0 0 0 7 (147595126341609) true = box34500_8_gram20_right := by decide +kernel

private def box34500_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram20_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_8_gram21_run0 : Option (Grid 11) := box34500_8_gram21_run0Rows.map Grid.ofRows
private theorem box34500_8_gram21_run0_eq : (box34500_8_gram20_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_8_gram21_run0 := by decide +kernel

private theorem box34500_8_gram21_run : box34500_8_gram20_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_8_gram21_run0 :=
  box34500_8_gram21_run0_eq

private def box34500_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram21_run0 0 0 4 7 (-46612339976207) false).map Grid.toRows)
private def box34500_8_gram21_left : Option (Grid 11) := box34500_8_gram21_leftRows.map Grid.ofRows
private theorem box34500_8_gram21_left_eq : splitChild? row34500Orientation.signs box34500_8_gram21_run0 0 0 4 7 (-46612339976207) false = box34500_8_gram21_left := by decide +kernel

private def box34500_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram21_run0 0 0 4 7 (-46612339976207) true).map Grid.toRows)
private def box34500_8_gram21_right : Option (Grid 11) := box34500_8_gram21_rightRows.map Grid.ofRows
private theorem box34500_8_gram21_right_eq : splitChild? row34500Orientation.signs box34500_8_gram21_run0 0 0 4 7 (-46612339976207) true = box34500_8_gram21_right := by decide +kernel

private def box34500_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram21_left.bind (run row34500Orientation.signs 8 0x709490749072927442707094907292744270))).map Grid.toRows)
private def box34500_8_gram22_run0 : Option (Grid 11) := box34500_8_gram22_run0Rows.map Grid.ofRows
private theorem box34500_8_gram22_run0_eq : (box34500_8_gram21_left.bind (run row34500Orientation.signs 8 0x709490749072927442707094907292744270)) = box34500_8_gram22_run0 := by decide +kernel

private def box34500_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram22_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_8_gram22_run8 : Option (Grid 11) := box34500_8_gram22_run8Rows.map Grid.ofRows
private theorem box34500_8_gram22_run8_eq : (box34500_8_gram22_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_8_gram22_run8 := by decide +kernel

private theorem box34500_8_gram22_run : box34500_8_gram21_left.bind (run row34500Orientation.signs 9 0x709490749072927442707094907292744270) = box34500_8_gram22_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749072927442707094907292744270 box34500_8_gram22_run0_eq (box34500_8_gram22_run8_eq)

def box34500_8_gram22 : Tree 11 := .close 9 0x709490749072927442707094907292744270
private theorem box34500_8_gram22_checked : box34500_8_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram22_run (by decide +kernel)

private def box34500_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram21_right.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072827175419041928021809870984093409140804391729072827121808470827092742174804384718041847042707140))).map Grid.toRows)
private def box34500_8_gram23_run0 : Option (Grid 11) := box34500_8_gram23_run0Rows.map Grid.ofRows
private theorem box34500_8_gram23_run0_eq : (box34500_8_gram21_right.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072827175419041928021809870984093409140804391729072827121808470827092742174804384718041847042707140)) = box34500_8_gram23_run0 := by decide +kernel

private def box34500_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run0.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490218098705410321052978093509390728271754190419280218098709840934091408043917290728271218084708270))).map Grid.toRows)
private def box34500_8_gram23_run8 : Option (Grid 11) := box34500_8_gram23_run8Rows.map Grid.ofRows
private theorem box34500_8_gram23_run8_eq : (box34500_8_gram23_run0.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490218098705410321052978093509390728271754190419280218098709840934091408043917290728271218084708270)) = box34500_8_gram23_run8 := by decide +kernel

private def box34500_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run8.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293809385438271534186217621849074902180987054103210529780935093907282717541904192802180987098409340))).map Grid.toRows)
private def box34500_8_gram23_run16 : Option (Grid 11) := box34500_8_gram23_run16Rows.map Grid.ofRows
private theorem box34500_8_gram23_run16_eq : (box34500_8_gram23_run8.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293809385438271534186217621849074902180987054103210529780935093907282717541904192802180987098409340)) = box34500_8_gram23_run16 := by decide +kernel

private def box34500_8_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run16.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072))).map Grid.toRows)
private def box34500_8_gram23_run24 : Option (Grid 11) := box34500_8_gram23_run24Rows.map Grid.ofRows
private theorem box34500_8_gram23_run24_eq : (box34500_8_gram23_run16.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072)) = box34500_8_gram23_run24 := by decide +kernel

private def box34500_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run24.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490))).map Grid.toRows)
private def box34500_8_gram23_run32 : Option (Grid 11) := box34500_8_gram23_run32Rows.map Grid.ofRows
private theorem box34500_8_gram23_run32_eq : (box34500_8_gram23_run24.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490)) = box34500_8_gram23_run32 := by decide +kernel

private def box34500_8_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run32.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293))).map Grid.toRows)
private def box34500_8_gram23_run40 : Option (Grid 11) := box34500_8_gram23_run40Rows.map Grid.ofRows
private theorem box34500_8_gram23_run40_eq : (box34500_8_gram23_run32.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293)) = box34500_8_gram23_run40 := by decide +kernel

private def box34500_8_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run40.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a2615261))).map Grid.toRows)
private def box34500_8_gram23_run48 : Option (Grid 11) := box34500_8_gram23_run48Rows.map Grid.ofRows
private theorem box34500_8_gram23_run48_eq : (box34500_8_gram23_run40.bind (run row34500Orientation.signs 8 0x21a55293218381a2a182a152a2818271a2615261)) = box34500_8_gram23_run48 := by decide +kernel

private def box34500_8_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram23_run48.bind (run row34500Orientation.signs 2 0x21a55293))).map Grid.toRows)
private def box34500_8_gram23_run56 : Option (Grid 11) := box34500_8_gram23_run56Rows.map Grid.ofRows
private theorem box34500_8_gram23_run56_eq : (box34500_8_gram23_run48.bind (run row34500Orientation.signs 2 0x21a55293)) = box34500_8_gram23_run56 := by decide +kernel

private theorem box34500_8_gram23_run : box34500_8_gram21_right.bind (run row34500Orientation.signs 58 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072827175419041928021809870984093409140804391729072827121808470827092742174804384718041847042707140) = box34500_8_gram23_run56 :=
  run_from_eq row34500Orientation.signs 8 50 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072827175419041928021809870984093409140804391729072827121808470827092742174804384718041847042707140 box34500_8_gram23_run0_eq (run_from_eq row34500Orientation.signs 8 42 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490218098705410321052978093509390728271754190419280218098709840934091408043917290728271218084708270 box34500_8_gram23_run8_eq (run_from_eq row34500Orientation.signs 8 34 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293809385438271534186217621849074902180987054103210529780935093907282717541904192802180987098409340 box34500_8_gram23_run16_eq (run_from_eq row34500Orientation.signs 8 26 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072 box34500_8_gram23_run24_eq (run_from_eq row34500Orientation.signs 8 18 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a16565746174529380938543827153418621762184907490 box34500_8_gram23_run32_eq (run_from_eq row34500Orientation.signs 8 10 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a165657461745293 box34500_8_gram23_run40_eq (run_from_eq row34500Orientation.signs 8 2 0x21a55293218381a2a182a152a2818271a2615261 box34500_8_gram23_run48_eq (box34500_8_gram23_run56_eq)))))))

def box34500_8_gram23 : Tree 11 := .close 58 0x21a55293218381a2a182a152a2818271a261526121807140321065a8a1656574617452938093854382715341862176218490749021809870541032105297809350939072827175419041928021809870984093409140804391729072827121808470827092742174804384718041847042707140
private theorem box34500_8_gram23_checked : box34500_8_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram23_run (by decide +kernel)

def box34500_8_gram21 : Tree 11 := .split 1 0x7130 4 7 (-46612339976207) box34500_8_gram22 box34500_8_gram23
private theorem box34500_8_gram21_checked : box34500_8_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box34500_8_gram21_run box34500_8_gram21_left_eq box34500_8_gram21_right_eq box34500_8_gram22_checked box34500_8_gram23_checked

private def box34500_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram20_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_8_gram24_run0 : Option (Grid 11) := box34500_8_gram24_run0Rows.map Grid.ofRows
private theorem box34500_8_gram24_run0_eq : (box34500_8_gram20_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_8_gram24_run0 := by decide +kernel

private theorem box34500_8_gram24_run : box34500_8_gram20_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_8_gram24_run0 :=
  box34500_8_gram24_run0_eq

private def box34500_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram24_run0 0 0 4 7 (-46612339976207) false).map Grid.toRows)
private def box34500_8_gram24_left : Option (Grid 11) := box34500_8_gram24_leftRows.map Grid.ofRows
private theorem box34500_8_gram24_left_eq : splitChild? row34500Orientation.signs box34500_8_gram24_run0 0 0 4 7 (-46612339976207) false = box34500_8_gram24_left := by decide +kernel

private def box34500_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram24_run0 0 0 4 7 (-46612339976207) true).map Grid.toRows)
private def box34500_8_gram24_right : Option (Grid 11) := box34500_8_gram24_rightRows.map Grid.ofRows
private theorem box34500_8_gram24_right_eq : splitChild? row34500Orientation.signs box34500_8_gram24_run0 0 0 4 7 (-46612339976207) true = box34500_8_gram24_right := by decide +kernel

private theorem box34500_8_gram25_run : box34500_8_gram24_left.bind (run row34500Orientation.signs 0 0x0) = box34500_8_gram24_left :=
  run_from_zero row34500Orientation.signs 0 box34500_8_gram24_left

private def box34500_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram24_left 0 0 0 7 (172840822932959) false).map Grid.toRows)
private def box34500_8_gram25_left : Option (Grid 11) := box34500_8_gram25_leftRows.map Grid.ofRows
private theorem box34500_8_gram25_left_eq : splitChild? row34500Orientation.signs box34500_8_gram24_left 0 0 0 7 (172840822932959) false = box34500_8_gram25_left := by decide +kernel

private def box34500_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram24_left 0 0 0 7 (172840822932959) true).map Grid.toRows)
private def box34500_8_gram25_right : Option (Grid 11) := box34500_8_gram25_rightRows.map Grid.ofRows
private theorem box34500_8_gram25_right_eq : splitChild? row34500Orientation.signs box34500_8_gram24_left 0 0 0 7 (172840822932959) true = box34500_8_gram25_right := by decide +kernel

private def box34500_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram25_left.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620917671949674607460727620917671946074607276209176967460749072607276209274607460727642427071407130))).map Grid.toRows)
private def box34500_8_gram26_run0 : Option (Grid 11) := box34500_8_gram26_run0Rows.map Grid.ofRows
private theorem box34500_8_gram26_run0_eq : (box34500_8_gram25_left.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620917671949674607460727620917671946074607276209176967460749072607276209274607460727642427071407130)) = box34500_8_gram26_run0 := by decide +kernel

private def box34500_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run0.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a16571947094617421748143659184717490964091409074904191749140917671949674904176209176719496746074607276209176719460746072762091769674607490726072))).map Grid.toRows)
private def box34500_8_gram26_run8 : Option (Grid 11) := box34500_8_gram26_run8Rows.map Grid.ofRows
private theorem box34500_8_gram26_run8_eq : (box34500_8_gram26_run0.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a16571947094617421748143659184717490964091409074904191749140917671949674904176209176719496746074607276209176719460746072762091769674607490726072)) = box34500_8_gram26_run8 := by decide +kernel

private def box34500_8_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run8.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a165719470946174217481436591847174909640914090749041917491409176719496749041762091767194967460746072762091767194))).map Grid.toRows)
private def box34500_8_gram26_run16 : Option (Grid 11) := box34500_8_gram26_run16Rows.map Grid.ofRows
private theorem box34500_8_gram26_run16_eq : (box34500_8_gram26_run8.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a165719470946174217481436591847174909640914090749041917491409176719496749041762091767194967460746072762091767194)) = box34500_8_gram26_run16 := by decide +kernel

private def box34500_8_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run16.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620))).map Grid.toRows)
private def box34500_8_gram26_run24 : Option (Grid 11) := box34500_8_gram26_run24Rows.map Grid.ofRows
private theorem box34500_8_gram26_run24_eq : (box34500_8_gram26_run16.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620)) = box34500_8_gram26_run24 := by decide +kernel

private def box34500_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run24.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a16571947094617421748143659184717490964091409074))).map Grid.toRows)
private def box34500_8_gram26_run32 : Option (Grid 11) := box34500_8_gram26_run32Rows.map Grid.ofRows
private theorem box34500_8_gram26_run32_eq : (box34500_8_gram26_run24.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a16571947094617421748143659184717490964091409074)) = box34500_8_gram26_run32 := by decide +kernel

private def box34500_8_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run32.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a165719470946174))).map Grid.toRows)
private def box34500_8_gram26_run40 : Option (Grid 11) := box34500_8_gram26_run40Rows.map Grid.ofRows
private theorem box34500_8_gram26_run40_eq : (box34500_8_gram26_run32.bind (run row34500Orientation.signs 8 0xa2818271a26121707140a165719470946174)) = box34500_8_gram26_run40 := by decide +kernel

private def box34500_8_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram26_run40.bind (run row34500Orientation.signs 1 0xa281))).map Grid.toRows)
private def box34500_8_gram26_run48 : Option (Grid 11) := box34500_8_gram26_run48Rows.map Grid.ofRows
private theorem box34500_8_gram26_run48_eq : (box34500_8_gram26_run40.bind (run row34500Orientation.signs 1 0xa281)) = box34500_8_gram26_run48 := by decide +kernel

private theorem box34500_8_gram26_run : box34500_8_gram25_left.bind (run row34500Orientation.signs 49 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620917671949674607460727620917671946074607276209176967460749072607276209274607460727642427071407130) = box34500_8_gram26_run48 :=
  run_from_eq row34500Orientation.signs 8 41 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620917671949674607460727620917671946074607276209176967460749072607276209274607460727642427071407130 box34500_8_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 33 0xa2818271a26121707140a16571947094617421748143659184717490964091409074904191749140917671949674904176209176719496746074607276209176719460746072762091769674607490726072 box34500_8_gram26_run8_eq (run_from_eq row34500Orientation.signs 8 25 0xa2818271a26121707140a165719470946174217481436591847174909640914090749041917491409176719496749041762091767194967460746072762091767194 box34500_8_gram26_run16_eq (run_from_eq row34500Orientation.signs 8 17 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620 box34500_8_gram26_run24_eq (run_from_eq row34500Orientation.signs 8 9 0xa2818271a26121707140a16571947094617421748143659184717490964091409074 box34500_8_gram26_run32_eq (run_from_eq row34500Orientation.signs 8 1 0xa2818271a26121707140a165719470946174 box34500_8_gram26_run40_eq (box34500_8_gram26_run48_eq))))))

def box34500_8_gram26 : Tree 11 := .close 49 0xa2818271a26121707140a1657194709461742174814365918471749096409140907490419174914091767194967490417620917671949674607460727620917671946074607276209176967460749072607276209274607460727642427071407130
private theorem box34500_8_gram26_checked : box34500_8_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram26_run (by decide +kernel)

private def box34500_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram25_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320))).map Grid.toRows)
private def box34500_8_gram27_run0 : Option (Grid 11) := box34500_8_gram27_run0Rows.map Grid.ofRows
private theorem box34500_8_gram27_run0_eq : (box34500_8_gram25_right.bind (run row34500Orientation.signs 8 0x918798328271213032707340714071307320)) = box34500_8_gram27_run0 := by decide +kernel

private def box34500_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram27_run0.bind (run row34500Orientation.signs 1 0x9187))).map Grid.toRows)
private def box34500_8_gram27_run8 : Option (Grid 11) := box34500_8_gram27_run8Rows.map Grid.ofRows
private theorem box34500_8_gram27_run8_eq : (box34500_8_gram27_run0.bind (run row34500Orientation.signs 1 0x9187)) = box34500_8_gram27_run8 := by decide +kernel

private theorem box34500_8_gram27_run : box34500_8_gram25_right.bind (run row34500Orientation.signs 9 0x918798328271213032707340714071307320) = box34500_8_gram27_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x918798328271213032707340714071307320 box34500_8_gram27_run0_eq (box34500_8_gram27_run8_eq)

private def box34500_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram27_run8 0 0 4 7 (-71858036567558) false).map Grid.toRows)
private def box34500_8_gram27_left : Option (Grid 11) := box34500_8_gram27_leftRows.map Grid.ofRows
private theorem box34500_8_gram27_left_eq : splitChild? row34500Orientation.signs box34500_8_gram27_run8 0 0 4 7 (-71858036567558) false = box34500_8_gram27_left := by decide +kernel

private def box34500_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram27_run8 0 0 4 7 (-71858036567558) true).map Grid.toRows)
private def box34500_8_gram27_right : Option (Grid 11) := box34500_8_gram27_rightRows.map Grid.ofRows
private theorem box34500_8_gram27_right_eq : splitChild? row34500Orientation.signs box34500_8_gram27_run8 0 0 4 7 (-71858036567558) true = box34500_8_gram27_right := by decide +kernel

private def box34500_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram27_left.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340914065a875949074854354918671847190417621213071949174327073407140))).map Grid.toRows)
private def box34500_8_gram28_run0 : Option (Grid 11) := box34500_8_gram28_run0Rows.map Grid.ofRows
private theorem box34500_8_gram28_run0_eq : (box34500_8_gram27_left.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340914065a875949074854354918671847190417621213071949174327073407140)) = box34500_8_gram28_run0 := by decide +kernel

private def box34500_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram28_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340914065a8759490748543549186718471))).map Grid.toRows)
private def box34500_8_gram28_run8 : Option (Grid 11) := box34500_8_gram28_run8Rows.map Grid.ofRows
private theorem box34500_8_gram28_run8_eq : (box34500_8_gram28_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340914065a8759490748543549186718471)) = box34500_8_gram28_run8 := by decide +kernel

private def box34500_8_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram28_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340))).map Grid.toRows)
private def box34500_8_gram28_run16 : Option (Grid 11) := box34500_8_gram28_run16Rows.map Grid.ofRows
private theorem box34500_8_gram28_run16_eq : (box34500_8_gram28_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a565747593854354919340)) = box34500_8_gram28_run16 := by decide +kernel

private def box34500_8_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram28_run16.bind (run row34500Orientation.signs 1 0x8651))).map Grid.toRows)
private def box34500_8_gram28_run24 : Option (Grid 11) := box34500_8_gram28_run24Rows.map Grid.ofRows
private theorem box34500_8_gram28_run24_eq : (box34500_8_gram28_run16.bind (run row34500Orientation.signs 1 0x8651)) = box34500_8_gram28_run24 := by decide +kernel

private theorem box34500_8_gram28_run : box34500_8_gram27_left.bind (run row34500Orientation.signs 25 0x865165a885a686a565747593854354919340914065a875949074854354918671847190417621213071949174327073407140) = box34500_8_gram28_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x865165a885a686a565747593854354919340914065a875949074854354918671847190417621213071949174327073407140 box34500_8_gram28_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x865165a885a686a565747593854354919340914065a8759490748543549186718471 box34500_8_gram28_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x865165a885a686a565747593854354919340 box34500_8_gram28_run16_eq (box34500_8_gram28_run24_eq)))

def box34500_8_gram28 : Tree 11 := .close 25 0x865165a885a686a565747593854354919340914065a875949074854354918671847190417621213071949174327073407140
private theorem box34500_8_gram28_checked : box34500_8_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram28_run (by decide +kernel)

private def box34500_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram27_right.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a261634096746174762121806174607480438072607276428471827142707140))).map Grid.toRows)
private def box34500_8_gram29_run0 : Option (Grid 11) := box34500_8_gram29_run0Rows.map Grid.ofRows
private theorem box34500_8_gram29_run0_eq : (box34500_8_gram27_right.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a261634096746174762121806174607480438072607276428471827142707140)) = box34500_8_gram29_run0 := by decide +kernel

private def box34500_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram29_run0.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a2616340967461747621218061746074))).map Grid.toRows)
private def box34500_8_gram29_run8 : Option (Grid 11) := box34500_8_gram29_run8Rows.map Grid.ofRows
private theorem box34500_8_gram29_run8_eq : (box34500_8_gram29_run0.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a2616340967461747621218061746074)) = box34500_8_gram29_run8 := by decide +kernel

private def box34500_8_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram29_run8.bind (run row34500Orientation.signs 5 0x61a56593a18281328271))).map Grid.toRows)
private def box34500_8_gram29_run16 : Option (Grid 11) := box34500_8_gram29_run16Rows.map Grid.ofRows
private theorem box34500_8_gram29_run16_eq : (box34500_8_gram29_run8.bind (run row34500Orientation.signs 5 0x61a56593a18281328271)) = box34500_8_gram29_run16 := by decide +kernel

private theorem box34500_8_gram29_run : box34500_8_gram27_right.bind (run row34500Orientation.signs 21 0x61a56593a18281328271a261634096746174762121806174607480438072607276428471827142707140) = box34500_8_gram29_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x61a56593a18281328271a261634096746174762121806174607480438072607276428471827142707140 box34500_8_gram29_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x61a56593a18281328271a2616340967461747621218061746074 box34500_8_gram29_run8_eq (box34500_8_gram29_run16_eq))

def box34500_8_gram29 : Tree 11 := .close 21 0x61a56593a18281328271a261634096746174762121806174607480438072607276428471827142707140
private theorem box34500_8_gram29_checked : box34500_8_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram29_run (by decide +kernel)

def box34500_8_gram27 : Tree 11 := .split 9 0x918798328271213032707340714071307320 4 7 (-71858036567558) box34500_8_gram28 box34500_8_gram29
private theorem box34500_8_gram27_checked : box34500_8_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram27_run box34500_8_gram27_left_eq box34500_8_gram27_right_eq box34500_8_gram28_checked box34500_8_gram29_checked

def box34500_8_gram25 : Tree 11 := .split 0 0x0 0 7 (172840822932959) box34500_8_gram26 box34500_8_gram27
private theorem box34500_8_gram25_checked : box34500_8_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box34500_8_gram25_run box34500_8_gram25_left_eq box34500_8_gram25_right_eq box34500_8_gram26_checked box34500_8_gram27_checked

private def box34500_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram24_right.bind (run row34500Orientation.signs 8 0x617476212180617482717621218082712160927460748270762042766074804380417620607484717341714071307620607460727642734142707140))).map Grid.toRows)
private def box34500_8_gram30_run0 : Option (Grid 11) := box34500_8_gram30_run0Rows.map Grid.ofRows
private theorem box34500_8_gram30_run0_eq : (box34500_8_gram24_right.bind (run row34500Orientation.signs 8 0x617476212180617482717621218082712160927460748270762042766074804380417620607484717341714071307620607460727642734142707140)) = box34500_8_gram30_run0 := by decide +kernel

private def box34500_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram30_run0.bind (run row34500Orientation.signs 8 0x6174762121806174827176212180827121609274607482707620427660748043804176206074847173417140))).map Grid.toRows)
private def box34500_8_gram30_run8 : Option (Grid 11) := box34500_8_gram30_run8Rows.map Grid.ofRows
private theorem box34500_8_gram30_run8_eq : (box34500_8_gram30_run0.bind (run row34500Orientation.signs 8 0x6174762121806174827176212180827121609274607482707620427660748043804176206074847173417140)) = box34500_8_gram30_run8 := by decide +kernel

private def box34500_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram30_run8.bind (run row34500Orientation.signs 8 0x61747621218061748271762121808271216092746074827076204276))).map Grid.toRows)
private def box34500_8_gram30_run16 : Option (Grid 11) := box34500_8_gram30_run16Rows.map Grid.ofRows
private theorem box34500_8_gram30_run16_eq : (box34500_8_gram30_run8.bind (run row34500Orientation.signs 8 0x61747621218061748271762121808271216092746074827076204276)) = box34500_8_gram30_run16 := by decide +kernel

private def box34500_8_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram30_run16.bind (run row34500Orientation.signs 6 0x617476212180617482717621))).map Grid.toRows)
private def box34500_8_gram30_run24 : Option (Grid 11) := box34500_8_gram30_run24Rows.map Grid.ofRows
private theorem box34500_8_gram30_run24_eq : (box34500_8_gram30_run16.bind (run row34500Orientation.signs 6 0x617476212180617482717621)) = box34500_8_gram30_run24 := by decide +kernel

private theorem box34500_8_gram30_run : box34500_8_gram24_right.bind (run row34500Orientation.signs 30 0x617476212180617482717621218082712160927460748270762042766074804380417620607484717341714071307620607460727642734142707140) = box34500_8_gram30_run24 :=
  run_from_eq row34500Orientation.signs 8 22 0x617476212180617482717621218082712160927460748270762042766074804380417620607484717341714071307620607460727642734142707140 box34500_8_gram30_run0_eq (run_from_eq row34500Orientation.signs 8 14 0x6174762121806174827176212180827121609274607482707620427660748043804176206074847173417140 box34500_8_gram30_run8_eq (run_from_eq row34500Orientation.signs 8 6 0x61747621218061748271762121808271216092746074827076204276 box34500_8_gram30_run16_eq (box34500_8_gram30_run24_eq)))

private def box34500_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram30_run24 0 0 0 7 (172840822932959) false).map Grid.toRows)
private def box34500_8_gram30_left : Option (Grid 11) := box34500_8_gram30_leftRows.map Grid.ofRows
private theorem box34500_8_gram30_left_eq : splitChild? row34500Orientation.signs box34500_8_gram30_run24 0 0 0 7 (172840822932959) false = box34500_8_gram30_left := by decide +kernel

private def box34500_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_8_gram30_run24 0 0 0 7 (172840822932959) true).map Grid.toRows)
private def box34500_8_gram30_right : Option (Grid 11) := box34500_8_gram30_rightRows.map Grid.ofRows
private theorem box34500_8_gram30_right_eq : splitChild? row34500Orientation.signs box34500_8_gram30_run24 0 0 0 7 (172840822932959) true = box34500_8_gram30_right := by decide +kernel

private def box34500_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram30_left.bind (run row34500Orientation.signs 8 0x21a55293a182a28182715271a26121805297617480438471754132707140))).map Grid.toRows)
private def box34500_8_gram31_run0 : Option (Grid 11) := box34500_8_gram31_run0Rows.map Grid.ofRows
private theorem box34500_8_gram31_run0_eq : (box34500_8_gram30_left.bind (run row34500Orientation.signs 8 0x21a55293a182a28182715271a26121805297617480438471754132707140)) = box34500_8_gram31_run0 := by decide +kernel

private def box34500_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram31_run0.bind (run row34500Orientation.signs 7 0x21a55293a182a28182715271a261))).map Grid.toRows)
private def box34500_8_gram31_run8 : Option (Grid 11) := box34500_8_gram31_run8Rows.map Grid.ofRows
private theorem box34500_8_gram31_run8_eq : (box34500_8_gram31_run0.bind (run row34500Orientation.signs 7 0x21a55293a182a28182715271a261)) = box34500_8_gram31_run8 := by decide +kernel

private theorem box34500_8_gram31_run : box34500_8_gram30_left.bind (run row34500Orientation.signs 15 0x21a55293a182a28182715271a26121805297617480438471754132707140) = box34500_8_gram31_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x21a55293a182a28182715271a26121805297617480438471754132707140 box34500_8_gram31_run0_eq (box34500_8_gram31_run8_eq)

def box34500_8_gram31 : Tree 11 := .close 15 0x21a55293a182a28182715271a26121805297617480438471754132707140
private theorem box34500_8_gram31_checked : box34500_8_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box34500_8_gram31_run (by decide +kernel)

private def box34500_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram30_right.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a28186718471827176214270327073407140))).map Grid.toRows)
private def box34500_8_gram32_run0 : Option (Grid 11) := box34500_8_gram32_run0Rows.map Grid.ofRows
private theorem box34500_8_gram32_run0_eq : (box34500_8_gram30_right.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a28186718471827176214270327073407140)) = box34500_8_gram32_run0 := by decide +kernel

private def box34500_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run0.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a281))).map Grid.toRows)
private def box34500_8_gram32_run8 : Option (Grid 11) := box34500_8_gram32_run8Rows.map Grid.ofRows
private theorem box34500_8_gram32_run8_eq : (box34500_8_gram32_run0.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a281)) = box34500_8_gram32_run8 := by decide +kernel

private def box34500_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run8.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a186))).map Grid.toRows)
private def box34500_8_gram32_run16 : Option (Grid 11) := box34500_8_gram32_run16Rows.map Grid.ofRows
private theorem box34500_8_gram32_run16_eq : (box34500_8_gram32_run8.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a186)) = box34500_8_gram32_run16 := by decide +kernel

private def box34500_8_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run16.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a261))).map Grid.toRows)
private def box34500_8_gram32_run24 : Option (Grid 11) := box34500_8_gram32_run24Rows.map Grid.ofRows
private theorem box34500_8_gram32_run24_eq : (box34500_8_gram32_run16.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a261)) = box34500_8_gram32_run24 := by decide +kernel

private def box34500_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run24.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a1656174607465935293))).map Grid.toRows)
private def box34500_8_gram32_run32 : Option (Grid 11) := box34500_8_gram32_run32Rows.map Grid.ofRows
private theorem box34500_8_gram32_run32_eq : (box34500_8_gram32_run24.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a1656174607465935293)) = box34500_8_gram32_run32 := by decide +kernel

private def box34500_8_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run32.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a061))).map Grid.toRows)
private def box34500_8_gram32_run40 : Option (Grid 11) := box34500_8_gram32_run40Rows.map Grid.ofRows
private theorem box34500_8_gram32_run40_eq : (box34500_8_gram32_run32.bind (run row34500Orientation.signs 8 0x105353a250a2a382a06250a1a2818271a261a061)) = box34500_8_gram32_run40 := by decide +kernel

private def box34500_8_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_8_gram32_run40.bind (run row34500Orientation.signs 2 0x105353a2))).map Grid.toRows)
private def box34500_8_gram32_run48 : Option (Grid 11) := box34500_8_gram32_run48Rows.map Grid.ofRows
private theorem box34500_8_gram32_run48_eq : (box34500_8_gram32_run40.bind (run row34500Orientation.signs 2 0x105353a2)) = box34500_8_gram32_run48 := by decide +kernel

private theorem box34500_8_gram32_run : box34500_8_gram30_right.bind (run row34500Orientation.signs 50 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a28186718471827176214270327073407140) = box34500_8_gram32_run48 :=
  run_from_eq row34500Orientation.signs 8 42 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a28186718471827176214270327073407140 box34500_8_gram32_run0_eq (run_from_eq row34500Orientation.signs 8 34 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a281 box34500_8_gram32_run8_eq (run_from_eq row34500Orientation.signs 8 26 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a186 box34500_8_gram32_run16_eq (run_from_eq row34500Orientation.signs 8 18 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a261 box34500_8_gram32_run24_eq (run_from_eq row34500Orientation.signs 8 10 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a1656174607465935293 box34500_8_gram32_run32_eq (run_from_eq row34500Orientation.signs 8 2 0x105353a250a2a382a06250a1a2818271a261a061 box34500_8_gram32_run40_eq (box34500_8_gram32_run48_eq))))))

def box34500_8_gram32 : Tree 11 := .close 50 0x105353a250a2a382a06250a1a2818271a261a0612160321021a5a16561746074659352938143a1826072a062813265a18271a26176212180964063408430328752a6a1869274617460748043907280726072a28186718471827176214270327073407140
private theorem box34500_8_gram32_checked : box34500_8_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box34500_8_gram32_run (by decide +kernel)

def box34500_8_gram30 : Tree 11 := .split 30 0x617476212180617482717621218082712160927460748270762042766074804380417620607484717341714071307620607460727642734142707140 0 7 (172840822932959) box34500_8_gram31 box34500_8_gram32
private theorem box34500_8_gram30_checked : box34500_8_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram30_run box34500_8_gram30_left_eq box34500_8_gram30_right_eq box34500_8_gram31_checked box34500_8_gram32_checked

def box34500_8_gram24 : Tree 11 := .split 2 0x71307320 4 7 (-46612339976207) box34500_8_gram25 box34500_8_gram30
private theorem box34500_8_gram24_checked : box34500_8_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram24_run box34500_8_gram24_left_eq box34500_8_gram24_right_eq box34500_8_gram25_checked box34500_8_gram30_checked

def box34500_8_gram20 : Tree 11 := .split 0 0x0 0 7 (147595126341609) box34500_8_gram21 box34500_8_gram24
private theorem box34500_8_gram20_checked : box34500_8_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram20_run box34500_8_gram20_left_eq box34500_8_gram20_right_eq box34500_8_gram21_checked box34500_8_gram24_checked

def box34500_8_gram8 : Tree 11 := .split 0 0x0 4 7 (-97103733158908) box34500_8_gram9 box34500_8_gram20
private theorem box34500_8_gram8_checked : box34500_8_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_8_gram8_run box34500_8_gram8_left_eq box34500_8_gram8_right_eq box34500_8_gram9_checked box34500_8_gram20_checked

def box34500_8_gram0 : Tree 11 := .split 5 0x3210a165549391539043 0 7 (97103733158908) box34500_8_gram1 box34500_8_gram8
private theorem box34500_8_gram0_checked : box34500_8_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_8_start = true :=
  Tree.checkToFrom_split_eq box34500_8_gram0_run box34500_8_gram0_left_eq box34500_8_gram0_right_eq box34500_8_gram1_checked box34500_8_gram8_checked

def box34500_8 : CoherenceTree 11 := .box box34500_8_gram0

theorem box34500_8_checked : box34500_8.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box34500_8_gram0)
    box34500_8_start_eq box34500_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

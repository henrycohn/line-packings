module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box12.Bounds

/-! # Gram checks for row 26369 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26369_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram0_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_12_gram1_run0 : Option (Grid 12) := box26369_12_gram1_run0Rows.map Grid.ofRows
private theorem box26369_12_gram1_run0_eq : (box26369_12_gram0_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_12_gram1_run0 := by decide +kernel

private theorem box26369_12_gram1_run : box26369_12_gram0_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_12_gram1_run0 :=
  box26369_12_gram1_run0_eq

private def box26369_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram1_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box26369_12_gram1_left : Option (Grid 12) := box26369_12_gram1_leftRows.map Grid.ofRows
private theorem box26369_12_gram1_left_eq : splitChild? row26369Orientation.signs box26369_12_gram1_run0 0 0 4 7 (-117589355706549) false = box26369_12_gram1_left := by decide +kernel

private def box26369_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram1_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box26369_12_gram1_right : Option (Grid 12) := box26369_12_gram1_rightRows.map Grid.ofRows
private theorem box26369_12_gram1_right_eq : splitChild? row26369Orientation.signs box26369_12_gram1_run0 0 0 4 7 (-117589355706549) true = box26369_12_gram1_right := by decide +kernel

private def box26369_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram1_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_12_gram2_run0 : Option (Grid 12) := box26369_12_gram2_run0Rows.map Grid.ofRows
private theorem box26369_12_gram2_run0_eq : (box26369_12_gram1_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_12_gram2_run0 := by decide +kernel

private theorem box26369_12_gram2_run : box26369_12_gram1_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_12_gram2_run0 :=
  box26369_12_gram2_run0_eq

private def box26369_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram2_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box26369_12_gram2_left : Option (Grid 12) := box26369_12_gram2_leftRows.map Grid.ofRows
private theorem box26369_12_gram2_left_eq : splitChild? row26369Orientation.signs box26369_12_gram2_run0 0 0 0 7 (72088758595503) false = box26369_12_gram2_left := by decide +kernel

private def box26369_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram2_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box26369_12_gram2_right : Option (Grid 12) := box26369_12_gram2_rightRows.map Grid.ofRows
private theorem box26369_12_gram2_right_eq : splitChild? row26369Orientation.signs box26369_12_gram2_run0 0 0 0 7 (72088758595503) true = box26369_12_gram2_right := by decide +kernel

private def box26369_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130))).map Grid.toRows)
private def box26369_12_gram3_run0 : Option (Grid 12) := box26369_12_gram3_run0Rows.map Grid.ofRows
private theorem box26369_12_gram3_run0_eq : (box26369_12_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130)) = box26369_12_gram3_run0 := by decide +kernel

private theorem box26369_12_gram3_run : box26369_12_gram2_left.bind (run row26369Orientation.signs 8 0x70949072704192707194907474307130) = box26369_12_gram3_run0 :=
  box26369_12_gram3_run0_eq

def box26369_12_gram3 : Tree 12 := .close 8 0x70949072704192707194907474307130
private theorem box26369_12_gram3_checked : box26369_12_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram3_run (by decide +kernel)

private def box26369_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram2_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_12_gram4_run0 : Option (Grid 12) := box26369_12_gram4_run0Rows.map Grid.ofRows
private theorem box26369_12_gram4_run0_eq : (box26369_12_gram2_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_12_gram4_run0 := by decide +kernel

private theorem box26369_12_gram4_run : box26369_12_gram2_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_12_gram4_run0 :=
  box26369_12_gram4_run0_eq

private def box26369_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram4_run0 0 0 4 7 (-157779918866198) false).map Grid.toRows)
private def box26369_12_gram4_left : Option (Grid 12) := box26369_12_gram4_leftRows.map Grid.ofRows
private theorem box26369_12_gram4_left_eq : splitChild? row26369Orientation.signs box26369_12_gram4_run0 0 0 4 7 (-157779918866198) false = box26369_12_gram4_left := by decide +kernel

private def box26369_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram4_run0 0 0 4 7 (-157779918866198) true).map Grid.toRows)
private def box26369_12_gram4_right : Option (Grid 12) := box26369_12_gram4_rightRows.map Grid.ofRows
private theorem box26369_12_gram4_right_eq : splitChild? row26369Orientation.signs box26369_12_gram4_run0 0 0 4 7 (-157779918866198) true = box26369_12_gram4_right := by decide +kernel

private def box26369_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340))).map Grid.toRows)
private def box26369_12_gram5_run0 : Option (Grid 12) := box26369_12_gram5_run0Rows.map Grid.ofRows
private theorem box26369_12_gram5_run0_eq : (box26369_12_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340)) = box26369_12_gram5_run0 := by decide +kernel

private theorem box26369_12_gram5_run : box26369_12_gram4_left.bind (run row26369Orientation.signs 5 0x71959184759384737340) = box26369_12_gram5_run0 :=
  box26369_12_gram5_run0_eq

def box26369_12_gram5 : Tree 12 := .close 5 0x71959184759384737340
private theorem box26369_12_gram5_checked : box26369_12_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram5_run (by decide +kernel)

private def box26369_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270))).map Grid.toRows)
private def box26369_12_gram6_run0 : Option (Grid 12) := box26369_12_gram6_run0Rows.map Grid.ofRows
private theorem box26369_12_gram6_run0_eq : (box26369_12_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270)) = box26369_12_gram6_run0 := by decide +kernel

private theorem box26369_12_gram6_run : box26369_12_gram4_right.bind (run row26369Orientation.signs 5 0x70949072924090744270) = box26369_12_gram6_run0 :=
  box26369_12_gram6_run0_eq

def box26369_12_gram6 : Tree 12 := .close 5 0x70949072924090744270
private theorem box26369_12_gram6_checked : box26369_12_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram6_run (by decide +kernel)

def box26369_12_gram4 : Tree 12 := .split 1 0x7130 4 7 (-157779918866198) box26369_12_gram5 box26369_12_gram6
private theorem box26369_12_gram4_checked : box26369_12_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram4_run box26369_12_gram4_left_eq box26369_12_gram4_right_eq box26369_12_gram5_checked box26369_12_gram6_checked

def box26369_12_gram2 : Tree 12 := .split 1 0x7340 0 7 (72088758595503) box26369_12_gram3 box26369_12_gram4
private theorem box26369_12_gram2_checked : box26369_12_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram2_run box26369_12_gram2_left_eq box26369_12_gram2_right_eq box26369_12_gram3_checked box26369_12_gram4_checked

private theorem box26369_12_gram7_run : box26369_12_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram1_right

private def box26369_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram1_right 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box26369_12_gram7_left : Option (Grid 12) := box26369_12_gram7_leftRows.map Grid.ofRows
private theorem box26369_12_gram7_left_eq : splitChild? row26369Orientation.signs box26369_12_gram1_right 0 0 0 7 (72088758595503) false = box26369_12_gram7_left := by decide +kernel

private def box26369_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram1_right 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box26369_12_gram7_right : Option (Grid 12) := box26369_12_gram7_rightRows.map Grid.ofRows
private theorem box26369_12_gram7_right_eq : splitChild? row26369Orientation.signs box26369_12_gram1_right 0 0 0 7 (72088758595503) true = box26369_12_gram7_right := by decide +kernel

private def box26369_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram7_left.bind (run row26369Orientation.signs 10 0x7320321042317130213032102130321021303270))).map Grid.toRows)
private def box26369_12_gram8_run0 : Option (Grid 12) := box26369_12_gram8_run0Rows.map Grid.ofRows
private theorem box26369_12_gram8_run0_eq : (box26369_12_gram7_left.bind (run row26369Orientation.signs 10 0x7320321042317130213032102130321021303270)) = box26369_12_gram8_run0 := by decide +kernel

private theorem box26369_12_gram8_run : box26369_12_gram7_left.bind (run row26369Orientation.signs 10 0x7320321042317130213032102130321021303270) = box26369_12_gram8_run0 :=
  box26369_12_gram8_run0_eq

private def box26369_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram8_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box26369_12_gram8_left : Option (Grid 12) := box26369_12_gram8_leftRows.map Grid.ofRows
private theorem box26369_12_gram8_left_eq : splitChild? row26369Orientation.signs box26369_12_gram8_run0 0 0 4 7 (-72088758595504) false = box26369_12_gram8_left := by decide +kernel

private def box26369_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram8_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box26369_12_gram8_right : Option (Grid 12) := box26369_12_gram8_rightRows.map Grid.ofRows
private theorem box26369_12_gram8_right_eq : splitChild? row26369Orientation.signs box26369_12_gram8_run0 0 0 4 7 (-72088758595504) true = box26369_12_gram8_right := by decide +kernel

private def box26369_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram8_left.bind (run row26369Orientation.signs 10 0x9074907292817041914074107194927490747140))).map Grid.toRows)
private def box26369_12_gram9_run0 : Option (Grid 12) := box26369_12_gram9_run0Rows.map Grid.ofRows
private theorem box26369_12_gram9_run0_eq : (box26369_12_gram8_left.bind (run row26369Orientation.signs 10 0x9074907292817041914074107194927490747140)) = box26369_12_gram9_run0 := by decide +kernel

private theorem box26369_12_gram9_run : box26369_12_gram8_left.bind (run row26369Orientation.signs 10 0x9074907292817041914074107194927490747140) = box26369_12_gram9_run0 :=
  box26369_12_gram9_run0_eq

def box26369_12_gram9 : Tree 12 := .close 10 0x9074907292817041914074107194927490747140
private theorem box26369_12_gram9_checked : box26369_12_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram9_run (by decide +kernel)

private def box26369_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram8_right.bind (run row26369Orientation.signs 30 0x742042979273937292417421427073407430423071302130732032109174928382737062764282714231602142703270734071302130703232707340))).map Grid.toRows)
private def box26369_12_gram10_run0 : Option (Grid 12) := box26369_12_gram10_run0Rows.map Grid.ofRows
private theorem box26369_12_gram10_run0_eq : (box26369_12_gram8_right.bind (run row26369Orientation.signs 30 0x742042979273937292417421427073407430423071302130732032109174928382737062764282714231602142703270734071302130703232707340)) = box26369_12_gram10_run0 := by decide +kernel

private theorem box26369_12_gram10_run : box26369_12_gram8_right.bind (run row26369Orientation.signs 30 0x742042979273937292417421427073407430423071302130732032109174928382737062764282714231602142703270734071302130703232707340) = box26369_12_gram10_run0 :=
  box26369_12_gram10_run0_eq

def box26369_12_gram10 : Tree 12 := .close 30 0x742042979273937292417421427073407430423071302130732032109174928382737062764282714231602142703270734071302130703232707340
private theorem box26369_12_gram10_checked : box26369_12_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram10_run (by decide +kernel)

def box26369_12_gram8 : Tree 12 := .split 10 0x7320321042317130213032102130321021303270 4 7 (-72088758595504) box26369_12_gram9 box26369_12_gram10
private theorem box26369_12_gram8_checked : box26369_12_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram8_run box26369_12_gram8_left_eq box26369_12_gram8_right_eq box26369_12_gram9_checked box26369_12_gram10_checked

private def box26369_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram7_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_12_gram11_run0 : Option (Grid 12) := box26369_12_gram11_run0Rows.map Grid.ofRows
private theorem box26369_12_gram11_run0_eq : (box26369_12_gram7_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_12_gram11_run0 := by decide +kernel

private theorem box26369_12_gram11_run : box26369_12_gram7_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_12_gram11_run0 :=
  box26369_12_gram11_run0_eq

private def box26369_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram11_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box26369_12_gram11_left : Option (Grid 12) := box26369_12_gram11_leftRows.map Grid.ofRows
private theorem box26369_12_gram11_left_eq : splitChild? row26369Orientation.signs box26369_12_gram11_run0 0 0 4 7 (-72088758595504) false = box26369_12_gram11_left := by decide +kernel

private def box26369_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram11_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box26369_12_gram11_right : Option (Grid 12) := box26369_12_gram11_rightRows.map Grid.ofRows
private theorem box26369_12_gram11_right_eq : splitChild? row26369Orientation.signs box26369_12_gram11_run0 0 0 4 7 (-72088758595504) true = box26369_12_gram11_right := by decide +kernel

private theorem box26369_12_gram12_run : box26369_12_gram11_left.bind (run row26369Orientation.signs 0 0x0) = box26369_12_gram11_left :=
  run_from_zero row26369Orientation.signs 0 box26369_12_gram11_left

private def box26369_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram11_left 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box26369_12_gram12_left : Option (Grid 12) := box26369_12_gram12_leftRows.map Grid.ofRows
private theorem box26369_12_gram12_left_eq : splitChild? row26369Orientation.signs box26369_12_gram11_left 0 0 0 7 (94839057151026) false = box26369_12_gram12_left := by decide +kernel

private def box26369_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram11_left 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box26369_12_gram12_right : Option (Grid 12) := box26369_12_gram12_rightRows.map Grid.ofRows
private theorem box26369_12_gram12_right_eq : splitChild? row26369Orientation.signs box26369_12_gram11_left 0 0 0 7 (94839057151026) true = box26369_12_gram12_right := by decide +kernel

private def box26369_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram12_left.bind (run row26369Orientation.signs 12 0x907292819140213092749074907282714270327073407140))).map Grid.toRows)
private def box26369_12_gram13_run0 : Option (Grid 12) := box26369_12_gram13_run0Rows.map Grid.ofRows
private theorem box26369_12_gram13_run0_eq : (box26369_12_gram12_left.bind (run row26369Orientation.signs 12 0x907292819140213092749074907282714270327073407140)) = box26369_12_gram13_run0 := by decide +kernel

private theorem box26369_12_gram13_run : box26369_12_gram12_left.bind (run row26369Orientation.signs 12 0x907292819140213092749074907282714270327073407140) = box26369_12_gram13_run0 :=
  box26369_12_gram13_run0_eq

def box26369_12_gram13 : Tree 12 := .close 12 0x907292819140213092749074907282714270327073407140
private theorem box26369_12_gram13_checked : box26369_12_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram13_run (by decide +kernel)

private def box26369_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram12_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_12_gram14_run0 : Option (Grid 12) := box26369_12_gram14_run0Rows.map Grid.ofRows
private theorem box26369_12_gram14_run0_eq : (box26369_12_gram12_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_12_gram14_run0 := by decide +kernel

private theorem box26369_12_gram14_run : box26369_12_gram12_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_12_gram14_run0 :=
  box26369_12_gram14_run0_eq

private def box26369_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram14_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box26369_12_gram14_left : Option (Grid 12) := box26369_12_gram14_leftRows.map Grid.ofRows
private theorem box26369_12_gram14_left_eq : splitChild? row26369Orientation.signs box26369_12_gram14_run0 0 0 4 7 (-94839057151027) false = box26369_12_gram14_left := by decide +kernel

private def box26369_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram14_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box26369_12_gram14_right : Option (Grid 12) := box26369_12_gram14_rightRows.map Grid.ofRows
private theorem box26369_12_gram14_right_eq : splitChild? row26369Orientation.signs box26369_12_gram14_run0 0 0 4 7 (-94839057151027) true = box26369_12_gram14_right := by decide +kernel

private def box26369_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram14_left.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140))).map Grid.toRows)
private def box26369_12_gram15_run0 : Option (Grid 12) := box26369_12_gram15_run0Rows.map Grid.ofRows
private theorem box26369_12_gram15_run0_eq : (box26369_12_gram14_left.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140)) = box26369_12_gram15_run0 := by decide +kernel

private theorem box26369_12_gram15_run : box26369_12_gram14_left.bind (run row26369Orientation.signs 8 0x90766094967490747642762142707140) = box26369_12_gram15_run0 :=
  box26369_12_gram15_run0_eq

def box26369_12_gram15 : Tree 12 := .close 8 0x90766094967490747642762142707140
private theorem box26369_12_gram15_checked : box26369_12_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram15_run (by decide +kernel)

private def box26369_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram14_right.bind (run row26369Orientation.signs 10 0x7096907660949674907460747642762142707140))).map Grid.toRows)
private def box26369_12_gram16_run0 : Option (Grid 12) := box26369_12_gram16_run0Rows.map Grid.ofRows
private theorem box26369_12_gram16_run0_eq : (box26369_12_gram14_right.bind (run row26369Orientation.signs 10 0x7096907660949674907460747642762142707140)) = box26369_12_gram16_run0 := by decide +kernel

private theorem box26369_12_gram16_run : box26369_12_gram14_right.bind (run row26369Orientation.signs 10 0x7096907660949674907460747642762142707140) = box26369_12_gram16_run0 :=
  box26369_12_gram16_run0_eq

def box26369_12_gram16 : Tree 12 := .close 10 0x7096907660949674907460747642762142707140
private theorem box26369_12_gram16_checked : box26369_12_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram16_run (by decide +kernel)

def box26369_12_gram14 : Tree 12 := .split 1 0x9072 4 7 (-94839057151027) box26369_12_gram15 box26369_12_gram16
private theorem box26369_12_gram14_checked : box26369_12_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram14_run box26369_12_gram14_left_eq box26369_12_gram14_right_eq box26369_12_gram15_checked box26369_12_gram16_checked

def box26369_12_gram12 : Tree 12 := .split 0 0x0 0 7 (94839057151026) box26369_12_gram13 box26369_12_gram14
private theorem box26369_12_gram12_checked : box26369_12_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram12_run box26369_12_gram12_left_eq box26369_12_gram12_right_eq box26369_12_gram13_checked box26369_12_gram14_checked

private def box26369_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram11_right.bind (run row26369Orientation.signs 6 0x321021303210217432707340))).map Grid.toRows)
private def box26369_12_gram17_run0 : Option (Grid 12) := box26369_12_gram17_run0Rows.map Grid.ofRows
private theorem box26369_12_gram17_run0_eq : (box26369_12_gram11_right.bind (run row26369Orientation.signs 6 0x321021303210217432707340)) = box26369_12_gram17_run0 := by decide +kernel

private theorem box26369_12_gram17_run : box26369_12_gram11_right.bind (run row26369Orientation.signs 6 0x321021303210217432707340) = box26369_12_gram17_run0 :=
  box26369_12_gram17_run0_eq

private def box26369_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram17_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box26369_12_gram17_left : Option (Grid 12) := box26369_12_gram17_leftRows.map Grid.ofRows
private theorem box26369_12_gram17_left_eq : splitChild? row26369Orientation.signs box26369_12_gram17_run0 0 0 0 7 (94839057151026) false = box26369_12_gram17_left := by decide +kernel

private def box26369_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram17_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box26369_12_gram17_right : Option (Grid 12) := box26369_12_gram17_rightRows.map Grid.ofRows
private theorem box26369_12_gram17_right_eq : splitChild? row26369Orientation.signs box26369_12_gram17_run0 0 0 0 7 (94839057151026) true = box26369_12_gram17_right := by decide +kernel

private def box26369_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram17_left.bind (run row26369Orientation.signs 32 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376a195827380739172907276424231a8217621632192307130213073203210a1958273917290729230913021307320321090722130927482714270327073407140))).map Grid.toRows)
private def box26369_12_gram18_run0 : Option (Grid 12) := box26369_12_gram18_run0Rows.map Grid.ofRows
private theorem box26369_12_gram18_run0_eq : (box26369_12_gram17_left.bind (run row26369Orientation.signs 32 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376a195827380739172907276424231a8217621632192307130213073203210a1958273917290729230913021307320321090722130927482714270327073407140)) = box26369_12_gram18_run0 := by decide +kernel

private def box26369_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram18_run0.bind (run row26369Orientation.signs 31 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376))).map Grid.toRows)
private def box26369_12_gram18_run32 : Option (Grid 12) := box26369_12_gram18_run32Rows.map Grid.ofRows
private theorem box26369_12_gram18_run32_eq : (box26369_12_gram18_run0.bind (run row26369Orientation.signs 31 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376)) = box26369_12_gram18_run32 := by decide +kernel

private theorem box26369_12_gram18_run : box26369_12_gram17_left.bind (run row26369Orientation.signs 63 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376a195827380739172907276424231a8217621632192307130213073203210a1958273917290729230913021307320321090722130927482714270327073407140) = box26369_12_gram18_run32 :=
  run_from_eq row26369Orientation.signs 32 31 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376a195827380739172907276424231a8217621632192307130213073203210a1958273917290729230913021307320321090722130927482714270327073407140 box26369_12_gram18_run0_eq (box26369_12_gram18_run32_eq)

def box26369_12_gram18 : Tree 12 := .close 63 0xa9329271a951a25193413270914073105297a387a18791a571a5a1959072a932a13275419041a821a32192309130713021307320a1203210a387a087a376a195827380739172907276424231a8217621632192307130213073203210a1958273917290729230913021307320321090722130927482714270327073407140
private theorem box26369_12_gram18_checked : box26369_12_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram18_run (by decide +kernel)

private def box26369_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram17_right.bind (run row26369Orientation.signs 21 0xa821a1959130321090722130321092744231213032102130321082702130807382714270327073407140))).map Grid.toRows)
private def box26369_12_gram19_run0 : Option (Grid 12) := box26369_12_gram19_run0Rows.map Grid.ofRows
private theorem box26369_12_gram19_run0_eq : (box26369_12_gram17_right.bind (run row26369Orientation.signs 21 0xa821a1959130321090722130321092744231213032102130321082702130807382714270327073407140)) = box26369_12_gram19_run0 := by decide +kernel

private theorem box26369_12_gram19_run : box26369_12_gram17_right.bind (run row26369Orientation.signs 21 0xa821a1959130321090722130321092744231213032102130321082702130807382714270327073407140) = box26369_12_gram19_run0 :=
  box26369_12_gram19_run0_eq

private def box26369_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram19_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box26369_12_gram19_left : Option (Grid 12) := box26369_12_gram19_leftRows.map Grid.ofRows
private theorem box26369_12_gram19_left_eq : splitChild? row26369Orientation.signs box26369_12_gram19_run0 0 0 4 7 (-49338460039981) false = box26369_12_gram19_left := by decide +kernel

private def box26369_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_12_gram19_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box26369_12_gram19_right : Option (Grid 12) := box26369_12_gram19_rightRows.map Grid.ofRows
private theorem box26369_12_gram19_right_eq : splitChild? row26369Orientation.signs box26369_12_gram19_run0 0 0 4 7 (-49338460039981) true = box26369_12_gram19_right := by decide +kernel

private def box26369_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram19_left.bind (run row26369Orientation.signs 13 0x9430931091a59074a98290728271a18771949274a18242707140))).map Grid.toRows)
private def box26369_12_gram20_run0 : Option (Grid 12) := box26369_12_gram20_run0Rows.map Grid.ofRows
private theorem box26369_12_gram20_run0_eq : (box26369_12_gram19_left.bind (run row26369Orientation.signs 13 0x9430931091a59074a98290728271a18771949274a18242707140)) = box26369_12_gram20_run0 := by decide +kernel

private theorem box26369_12_gram20_run : box26369_12_gram19_left.bind (run row26369Orientation.signs 13 0x9430931091a59074a98290728271a18771949274a18242707140) = box26369_12_gram20_run0 :=
  box26369_12_gram20_run0_eq

def box26369_12_gram20 : Tree 12 := .close 13 0x9430931091a59074a98290728271a18771949274a18242707140
private theorem box26369_12_gram20_checked : box26369_12_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box26369_12_gram20_run (by decide +kernel)

private def box26369_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram19_right.bind (run row26369Orientation.signs 32 0x9851914085a781a791a571a5a19585938143a98291729072a132a8218521a3218470827021305297a387a187a376a1959274917481438043a18276428271754184704270327073407140))).map Grid.toRows)
private def box26369_12_gram21_run0 : Option (Grid 12) := box26369_12_gram21_run0Rows.map Grid.ofRows
private theorem box26369_12_gram21_run0_eq : (box26369_12_gram19_right.bind (run row26369Orientation.signs 32 0x9851914085a781a791a571a5a19585938143a98291729072a132a8218521a3218470827021305297a387a187a376a1959274917481438043a18276428271754184704270327073407140)) = box26369_12_gram21_run0 := by decide +kernel

private def box26369_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_12_gram21_run0.bind (run row26369Orientation.signs 5 0x9851914085a781a791a5))).map Grid.toRows)
private def box26369_12_gram21_run32 : Option (Grid 12) := box26369_12_gram21_run32Rows.map Grid.ofRows
private theorem box26369_12_gram21_run32_eq : (box26369_12_gram21_run0.bind (run row26369Orientation.signs 5 0x9851914085a781a791a5)) = box26369_12_gram21_run32 := by decide +kernel

private theorem box26369_12_gram21_run : box26369_12_gram19_right.bind (run row26369Orientation.signs 37 0x9851914085a781a791a571a5a19585938143a98291729072a132a8218521a3218470827021305297a387a187a376a1959274917481438043a18276428271754184704270327073407140) = box26369_12_gram21_run32 :=
  run_from_eq row26369Orientation.signs 32 5 0x9851914085a781a791a571a5a19585938143a98291729072a132a8218521a3218470827021305297a387a187a376a1959274917481438043a18276428271754184704270327073407140 box26369_12_gram21_run0_eq (box26369_12_gram21_run32_eq)

def box26369_12_gram21 : Tree 12 := .close 37 0x9851914085a781a791a571a5a19585938143a98291729072a132a8218521a3218470827021305297a387a187a376a1959274917481438043a18276428271754184704270327073407140
private theorem box26369_12_gram21_checked : box26369_12_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box26369_12_gram21_run (by decide +kernel)

def box26369_12_gram19 : Tree 12 := .split 21 0xa821a1959130321090722130321092744231213032102130321082702130807382714270327073407140 4 7 (-49338460039981) box26369_12_gram20 box26369_12_gram21
private theorem box26369_12_gram19_checked : box26369_12_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram19_run box26369_12_gram19_left_eq box26369_12_gram19_right_eq box26369_12_gram20_checked box26369_12_gram21_checked

def box26369_12_gram17 : Tree 12 := .split 6 0x321021303210217432707340 0 7 (94839057151026) box26369_12_gram18 box26369_12_gram19
private theorem box26369_12_gram17_checked : box26369_12_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram17_run box26369_12_gram17_left_eq box26369_12_gram17_right_eq box26369_12_gram18_checked box26369_12_gram19_checked

def box26369_12_gram11 : Tree 12 := .split 1 0x7130 4 7 (-72088758595504) box26369_12_gram12 box26369_12_gram17
private theorem box26369_12_gram11_checked : box26369_12_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram11_run box26369_12_gram11_left_eq box26369_12_gram11_right_eq box26369_12_gram12_checked box26369_12_gram17_checked

def box26369_12_gram7 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box26369_12_gram8 box26369_12_gram11
private theorem box26369_12_gram7_checked : box26369_12_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_12_gram7_run box26369_12_gram7_left_eq box26369_12_gram7_right_eq box26369_12_gram8_checked box26369_12_gram11_checked

def box26369_12_gram1 : Tree 12 := .split 1 0x7340 4 7 (-117589355706549) box26369_12_gram2 box26369_12_gram7
theorem box26369_12_gram1_checked : box26369_12_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_12_gram1_run box26369_12_gram1_left_eq box26369_12_gram1_right_eq box26369_12_gram2_checked box26369_12_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

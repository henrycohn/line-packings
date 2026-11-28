module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27133_0_start : Option (Grid 12) := box27133_0_startRows.map Grid.ofRows
private theorem box27133_0_start_eq : (some (angleStart row27133Pattern row27133Cuts (203787883138514, 204157319045446))) = box27133_0_start := by decide +kernel

private def box27133_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_start.bind (run row27133Orientation.signs 14 0x9281903142302130321093842130321070a221303210a04390412130))).map Grid.toRows)
private def box27133_0_gram0_run0 : Option (Grid 12) := box27133_0_gram0_run0Rows.map Grid.ofRows
private theorem box27133_0_gram0_run0_eq : (box27133_0_start.bind (run row27133Orientation.signs 14 0x9281903142302130321093842130321070a221303210a04390412130)) = box27133_0_gram0_run0 := by decide +kernel

private theorem box27133_0_gram0_run : box27133_0_start.bind (run row27133Orientation.signs 14 0x9281903142302130321093842130321070a221303210a04390412130) = box27133_0_gram0_run0 :=
  box27133_0_gram0_run0_eq

private def box27133_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27133_0_gram0_left : Option (Grid 12) := box27133_0_gram0_leftRows.map Grid.ofRows
private theorem box27133_0_gram0_left_eq : splitChild? row27133Orientation.signs box27133_0_gram0_run0 0 0 4 7 (-108883598559678) false = box27133_0_gram0_left := by decide +kernel

private def box27133_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27133_0_gram0_right : Option (Grid 12) := box27133_0_gram0_rightRows.map Grid.ofRows
private theorem box27133_0_gram0_right_eq : splitChild? row27133Orientation.signs box27133_0_gram0_run0 0 0 4 7 (-108883598559678) true = box27133_0_gram0_right := by decide +kernel

private theorem box27133_0_gram1_run : box27133_0_gram0_left.bind (run row27133Orientation.signs 0 0x0) = box27133_0_gram0_left :=
  run_from_zero row27133Orientation.signs 0 box27133_0_gram0_left

private def box27133_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram0_left 0 0 0 7 (111307121307477) false).map Grid.toRows)
private def box27133_0_gram1_left : Option (Grid 12) := box27133_0_gram1_leftRows.map Grid.ofRows
private theorem box27133_0_gram1_left_eq : splitChild? row27133Orientation.signs box27133_0_gram0_left 0 0 0 7 (111307121307477) false = box27133_0_gram1_left := by decide +kernel

private def box27133_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram0_left 0 0 0 7 (111307121307477) true).map Grid.toRows)
private def box27133_0_gram1_right : Option (Grid 12) := box27133_0_gram1_rightRows.map Grid.ofRows
private theorem box27133_0_gram1_right_eq : splitChild? row27133Orientation.signs box27133_0_gram0_left 0 0 0 7 (111307121307477) true = box27133_0_gram1_right := by decide +kernel

private def box27133_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram1_left.bind (run row27133Orientation.signs 5 0x90749072749070949072))).map Grid.toRows)
private def box27133_0_gram2_run0 : Option (Grid 12) := box27133_0_gram2_run0Rows.map Grid.ofRows
private theorem box27133_0_gram2_run0_eq : (box27133_0_gram1_left.bind (run row27133Orientation.signs 5 0x90749072749070949072)) = box27133_0_gram2_run0 := by decide +kernel

private theorem box27133_0_gram2_run : box27133_0_gram1_left.bind (run row27133Orientation.signs 5 0x90749072749070949072) = box27133_0_gram2_run0 :=
  box27133_0_gram2_run0_eq

def box27133_0_gram2 : Tree 12 := .close 5 0x90749072749070949072
private theorem box27133_0_gram2_checked : box27133_0_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_0_gram2_run (by decide +kernel)

private def box27133_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram1_right.bind (run row27133Orientation.signs 3 0x849380919072))).map Grid.toRows)
private def box27133_0_gram3_run0 : Option (Grid 12) := box27133_0_gram3_run0Rows.map Grid.ofRows
private theorem box27133_0_gram3_run0_eq : (box27133_0_gram1_right.bind (run row27133Orientation.signs 3 0x849380919072)) = box27133_0_gram3_run0 := by decide +kernel

private theorem box27133_0_gram3_run : box27133_0_gram1_right.bind (run row27133Orientation.signs 3 0x849380919072) = box27133_0_gram3_run0 :=
  box27133_0_gram3_run0_eq

private def box27133_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram3_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27133_0_gram3_left : Option (Grid 12) := box27133_0_gram3_leftRows.map Grid.ofRows
private theorem box27133_0_gram3_left_eq : splitChild? row27133Orientation.signs box27133_0_gram3_run0 0 0 4 7 (-156520458802562) false = box27133_0_gram3_left := by decide +kernel

private def box27133_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram3_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27133_0_gram3_right : Option (Grid 12) := box27133_0_gram3_rightRows.map Grid.ofRows
private theorem box27133_0_gram3_right_eq : splitChild? row27133Orientation.signs box27133_0_gram3_run0 0 0 4 7 (-156520458802562) true = box27133_0_gram3_right := by decide +kernel

private def box27133_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram3_left.bind (run row27133Orientation.signs 20 0x21402130421032104297219771a492a3423121303210a1982197428771a4a894a1947184a9748430))).map Grid.toRows)
private def box27133_0_gram4_run0 : Option (Grid 12) := box27133_0_gram4_run0Rows.map Grid.ofRows
private theorem box27133_0_gram4_run0_eq : (box27133_0_gram3_left.bind (run row27133Orientation.signs 20 0x21402130421032104297219771a492a3423121303210a1982197428771a4a894a1947184a9748430)) = box27133_0_gram4_run0 := by decide +kernel

private theorem box27133_0_gram4_run : box27133_0_gram3_left.bind (run row27133Orientation.signs 20 0x21402130421032104297219771a492a3423121303210a1982197428771a4a894a1947184a9748430) = box27133_0_gram4_run0 :=
  box27133_0_gram4_run0_eq

def box27133_0_gram4 : Tree 12 := .close 20 0x21402130421032104297219771a492a3423121303210a1982197428771a4a894a1947184a9748430
private theorem box27133_0_gram4_checked : box27133_0_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27133_0_gram4_run (by decide +kernel)

private def box27133_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram3_right.bind (run row27133Orientation.signs 22 0x8094709490848430809490848430809490848430809490848430809484308094843080948430809490848430))).map Grid.toRows)
private def box27133_0_gram5_run0 : Option (Grid 12) := box27133_0_gram5_run0Rows.map Grid.ofRows
private theorem box27133_0_gram5_run0_eq : (box27133_0_gram3_right.bind (run row27133Orientation.signs 22 0x8094709490848430809490848430809490848430809490848430809484308094843080948430809490848430)) = box27133_0_gram5_run0 := by decide +kernel

private theorem box27133_0_gram5_run : box27133_0_gram3_right.bind (run row27133Orientation.signs 22 0x8094709490848430809490848430809490848430809490848430809484308094843080948430809490848430) = box27133_0_gram5_run0 :=
  box27133_0_gram5_run0_eq

private def box27133_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram5_run0 0 0 0 7 (163206307523149) false).map Grid.toRows)
private def box27133_0_gram5_left : Option (Grid 12) := box27133_0_gram5_leftRows.map Grid.ofRows
private theorem box27133_0_gram5_left_eq : splitChild? row27133Orientation.signs box27133_0_gram5_run0 0 0 0 7 (163206307523149) false = box27133_0_gram5_left := by decide +kernel

private def box27133_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram5_run0 0 0 0 7 (163206307523149) true).map Grid.toRows)
private def box27133_0_gram5_right : Option (Grid 12) := box27133_0_gram5_rightRows.map Grid.ofRows
private theorem box27133_0_gram5_right_eq : splitChild? row27133Orientation.signs box27133_0_gram5_run0 0 0 0 7 (163206307523149) true = box27133_0_gram5_right := by decide +kernel

private def box27133_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270))).map Grid.toRows)
private def box27133_0_gram6_run0 : Option (Grid 12) := box27133_0_gram6_run0Rows.map Grid.ofRows
private theorem box27133_0_gram6_run0_eq : (box27133_0_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270)) = box27133_0_gram6_run0 := by decide +kernel

private theorem box27133_0_gram6_run : box27133_0_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270) = box27133_0_gram6_run0 :=
  box27133_0_gram6_run0_eq

def box27133_0_gram6 : Tree 12 := .close 4 0x9074907292818270
private theorem box27133_0_gram6_checked : box27133_0_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_0_gram6_run (by decide +kernel)

private def box27133_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram5_right.bind (run row27133Orientation.signs 8 0x98408430809490849072928182708430))).map Grid.toRows)
private def box27133_0_gram7_run0 : Option (Grid 12) := box27133_0_gram7_run0Rows.map Grid.ofRows
private theorem box27133_0_gram7_run0_eq : (box27133_0_gram5_right.bind (run row27133Orientation.signs 8 0x98408430809490849072928182708430)) = box27133_0_gram7_run0 := by decide +kernel

private theorem box27133_0_gram7_run : box27133_0_gram5_right.bind (run row27133Orientation.signs 8 0x98408430809490849072928182708430) = box27133_0_gram7_run0 :=
  box27133_0_gram7_run0_eq

def box27133_0_gram7 : Tree 12 := .close 8 0x98408430809490849072928182708430
private theorem box27133_0_gram7_checked : box27133_0_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27133_0_gram7_run (by decide +kernel)

def box27133_0_gram5 : Tree 12 := .split 22 0x8094709490848430809490848430809490848430809490848430809484308094843080948430809490848430 0 7 (163206307523149) box27133_0_gram6 box27133_0_gram7
private theorem box27133_0_gram5_checked : box27133_0_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box27133_0_gram5_run box27133_0_gram5_left_eq box27133_0_gram5_right_eq box27133_0_gram6_checked box27133_0_gram7_checked

def box27133_0_gram3 : Tree 12 := .split 3 0x849380919072 4 7 (-156520458802562) box27133_0_gram4 box27133_0_gram5
private theorem box27133_0_gram3_checked : box27133_0_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27133_0_gram3_run box27133_0_gram3_left_eq box27133_0_gram3_right_eq box27133_0_gram4_checked box27133_0_gram5_checked

def box27133_0_gram1 : Tree 12 := .split 0 0x0 0 7 (111307121307477) box27133_0_gram2 box27133_0_gram3
private theorem box27133_0_gram1_checked : box27133_0_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_0_gram1_run box27133_0_gram1_left_eq box27133_0_gram1_right_eq box27133_0_gram2_checked box27133_0_gram3_checked

private def box27133_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram0_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_0_gram8_run0 : Option (Grid 12) := box27133_0_gram8_run0Rows.map Grid.ofRows
private theorem box27133_0_gram8_run0_eq : (box27133_0_gram0_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_0_gram8_run0 := by decide +kernel

private theorem box27133_0_gram8_run : box27133_0_gram0_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_0_gram8_run0 :=
  box27133_0_gram8_run0_eq

private def box27133_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram8_run0 0 0 0 7 (111307121307477) false).map Grid.toRows)
private def box27133_0_gram8_left : Option (Grid 12) := box27133_0_gram8_leftRows.map Grid.ofRows
private theorem box27133_0_gram8_left_eq : splitChild? row27133Orientation.signs box27133_0_gram8_run0 0 0 0 7 (111307121307477) false = box27133_0_gram8_left := by decide +kernel

private def box27133_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram8_run0 0 0 0 7 (111307121307477) true).map Grid.toRows)
private def box27133_0_gram8_right : Option (Grid 12) := box27133_0_gram8_rightRows.map Grid.ofRows
private theorem box27133_0_gram8_right_eq : splitChild? row27133Orientation.signs box27133_0_gram8_run0 0 0 0 7 (111307121307477) true = box27133_0_gram8_right := by decide +kernel

private def box27133_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072))).map Grid.toRows)
private def box27133_0_gram9_run0 : Option (Grid 12) := box27133_0_gram9_run0Rows.map Grid.ofRows
private theorem box27133_0_gram9_run0_eq : (box27133_0_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072)) = box27133_0_gram9_run0 := by decide +kernel

private theorem box27133_0_gram9_run : box27133_0_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072) = box27133_0_gram9_run0 :=
  box27133_0_gram9_run0_eq

def box27133_0_gram9 : Tree 12 := .close 4 0xa097a094a0729072
private theorem box27133_0_gram9_checked : box27133_0_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27133_0_gram9_run (by decide +kernel)

private def box27133_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram8_right.bind (run row27133Orientation.signs 15 0x809484308094843080948430809484308094903193848430849380919072))).map Grid.toRows)
private def box27133_0_gram10_run0 : Option (Grid 12) := box27133_0_gram10_run0Rows.map Grid.ofRows
private theorem box27133_0_gram10_run0_eq : (box27133_0_gram8_right.bind (run row27133Orientation.signs 15 0x809484308094843080948430809484308094903193848430849380919072)) = box27133_0_gram10_run0 := by decide +kernel

private theorem box27133_0_gram10_run : box27133_0_gram8_right.bind (run row27133Orientation.signs 15 0x809484308094843080948430809484308094903193848430849380919072) = box27133_0_gram10_run0 :=
  box27133_0_gram10_run0_eq

private def box27133_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram10_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27133_0_gram10_left : Option (Grid 12) := box27133_0_gram10_leftRows.map Grid.ofRows
private theorem box27133_0_gram10_left_eq : splitChild? row27133Orientation.signs box27133_0_gram10_run0 0 0 4 7 (-61246738316794) false = box27133_0_gram10_left := by decide +kernel

private def box27133_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram10_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27133_0_gram10_right : Option (Grid 12) := box27133_0_gram10_rightRows.map Grid.ofRows
private theorem box27133_0_gram10_right_eq : splitChild? row27133Orientation.signs box27133_0_gram10_run0 0 0 4 7 (-61246738316794) true = box27133_0_gram10_right := by decide +kernel

private def box27133_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram10_left.bind (run row27133Orientation.signs 2 0x42977094))).map Grid.toRows)
private def box27133_0_gram11_run0 : Option (Grid 12) := box27133_0_gram11_run0Rows.map Grid.ofRows
private theorem box27133_0_gram11_run0_eq : (box27133_0_gram10_left.bind (run row27133Orientation.signs 2 0x42977094)) = box27133_0_gram11_run0 := by decide +kernel

private theorem box27133_0_gram11_run : box27133_0_gram10_left.bind (run row27133Orientation.signs 2 0x42977094) = box27133_0_gram11_run0 :=
  box27133_0_gram11_run0_eq

private def box27133_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram11_run0 0 0 0 7 (169604117502194) false).map Grid.toRows)
private def box27133_0_gram11_left : Option (Grid 12) := box27133_0_gram11_leftRows.map Grid.ofRows
private theorem box27133_0_gram11_left_eq : splitChild? row27133Orientation.signs box27133_0_gram11_run0 0 0 0 7 (169604117502194) false = box27133_0_gram11_left := by decide +kernel

private def box27133_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_0_gram11_run0 0 0 0 7 (169604117502194) true).map Grid.toRows)
private def box27133_0_gram11_right : Option (Grid 12) := box27133_0_gram11_rightRows.map Grid.ofRows
private theorem box27133_0_gram11_right_eq : splitChild? row27133Orientation.signs box27133_0_gram11_run0 0 0 0 7 (169604117502194) true = box27133_0_gram11_right := by decide +kernel

private def box27133_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram11_left.bind (run row27133Orientation.signs 6 0x403232414231427032707340))).map Grid.toRows)
private def box27133_0_gram12_run0 : Option (Grid 12) := box27133_0_gram12_run0Rows.map Grid.ofRows
private theorem box27133_0_gram12_run0_eq : (box27133_0_gram11_left.bind (run row27133Orientation.signs 6 0x403232414231427032707340)) = box27133_0_gram12_run0 := by decide +kernel

private theorem box27133_0_gram12_run : box27133_0_gram11_left.bind (run row27133Orientation.signs 6 0x403232414231427032707340) = box27133_0_gram12_run0 :=
  box27133_0_gram12_run0_eq

def box27133_0_gram12 : Tree 12 := .close 6 0x403232414231427032707340
private theorem box27133_0_gram12_checked : box27133_0_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box27133_0_gram12_run (by decide +kernel)

private def box27133_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram11_right.bind (run row27133Orientation.signs 6 0x984084308094907292818270))).map Grid.toRows)
private def box27133_0_gram13_run0 : Option (Grid 12) := box27133_0_gram13_run0Rows.map Grid.ofRows
private theorem box27133_0_gram13_run0_eq : (box27133_0_gram11_right.bind (run row27133Orientation.signs 6 0x984084308094907292818270)) = box27133_0_gram13_run0 := by decide +kernel

private theorem box27133_0_gram13_run : box27133_0_gram11_right.bind (run row27133Orientation.signs 6 0x984084308094907292818270) = box27133_0_gram13_run0 :=
  box27133_0_gram13_run0_eq

def box27133_0_gram13 : Tree 12 := .close 6 0x984084308094907292818270
private theorem box27133_0_gram13_checked : box27133_0_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box27133_0_gram13_run (by decide +kernel)

def box27133_0_gram11 : Tree 12 := .split 2 0x42977094 0 7 (169604117502194) box27133_0_gram12 box27133_0_gram13
private theorem box27133_0_gram11_checked : box27133_0_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27133_0_gram11_run box27133_0_gram11_left_eq box27133_0_gram11_right_eq box27133_0_gram12_checked box27133_0_gram13_checked

private def box27133_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_0_gram10_right.bind (run row27133Orientation.signs 12 0x9831984093409140931090a7a087a894a0947084a9748430))).map Grid.toRows)
private def box27133_0_gram14_run0 : Option (Grid 12) := box27133_0_gram14_run0Rows.map Grid.ofRows
private theorem box27133_0_gram14_run0_eq : (box27133_0_gram10_right.bind (run row27133Orientation.signs 12 0x9831984093409140931090a7a087a894a0947084a9748430)) = box27133_0_gram14_run0 := by decide +kernel

private theorem box27133_0_gram14_run : box27133_0_gram10_right.bind (run row27133Orientation.signs 12 0x9831984093409140931090a7a087a894a0947084a9748430) = box27133_0_gram14_run0 :=
  box27133_0_gram14_run0_eq

def box27133_0_gram14 : Tree 12 := .close 12 0x9831984093409140931090a7a087a894a0947084a9748430
private theorem box27133_0_gram14_checked : box27133_0_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27133_0_gram14_run (by decide +kernel)

def box27133_0_gram10 : Tree 12 := .split 15 0x809484308094843080948430809484308094903193848430849380919072 4 7 (-61246738316794) box27133_0_gram11 box27133_0_gram14
private theorem box27133_0_gram10_checked : box27133_0_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27133_0_gram10_run box27133_0_gram10_left_eq box27133_0_gram10_right_eq box27133_0_gram11_checked box27133_0_gram14_checked

def box27133_0_gram8 : Tree 12 := .split 1 0xa974 0 7 (111307121307477) box27133_0_gram9 box27133_0_gram10
private theorem box27133_0_gram8_checked : box27133_0_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_0_gram8_run box27133_0_gram8_left_eq box27133_0_gram8_right_eq box27133_0_gram9_checked box27133_0_gram10_checked

def box27133_0_gram0 : Tree 12 := .split 14 0x9281903142302130321093842130321070a221303210a04390412130 4 7 (-108883598559678) box27133_0_gram1 box27133_0_gram8
private theorem box27133_0_gram0_checked : box27133_0_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_0_start = true :=
  Tree.checkToFrom_split_eq box27133_0_gram0_run box27133_0_gram0_left_eq box27133_0_gram0_right_eq box27133_0_gram1_checked box27133_0_gram8_checked

def box27133_0 : CoherenceTree 12 := .box box27133_0_gram0

theorem box27133_0_checked : box27133_0.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27133_0_gram0)
    box27133_0_start_eq box27133_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

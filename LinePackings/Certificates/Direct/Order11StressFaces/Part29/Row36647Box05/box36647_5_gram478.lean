module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram478_run : box36647_5_gram336_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram336_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram336_right

private def box36647_5_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_right 0 0 5 6 (94653691289030) false).map Grid.toRows)
private def box36647_5_gram478_left : Option (Grid 11) := box36647_5_gram478_leftRows.map Grid.ofRows
private theorem box36647_5_gram478_left_eq : splitChild? row36647Orientation.signs box36647_5_gram336_right 0 0 5 6 (94653691289030) false = box36647_5_gram478_left := by decide +kernel

private def box36647_5_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_right 0 0 5 6 (94653691289030) true).map Grid.toRows)
private def box36647_5_gram478_right : Option (Grid 11) := box36647_5_gram478_rightRows.map Grid.ofRows
private theorem box36647_5_gram478_right_eq : splitChild? row36647Orientation.signs box36647_5_gram336_right 0 0 5 6 (94653691289030) true = box36647_5_gram478_right := by decide +kernel

private def box36647_5_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram478_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_5_gram479_run0 : Option (Grid 11) := box36647_5_gram479_run0Rows.map Grid.ofRows
private theorem box36647_5_gram479_run0_eq : (box36647_5_gram478_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_5_gram479_run0 := by decide +kernel

private theorem box36647_5_gram479_run : box36647_5_gram478_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_5_gram479_run0 :=
  box36647_5_gram479_run0_eq

private def box36647_5_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram479_run0 0 0 4 5 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram479_left : Option (Grid 11) := box36647_5_gram479_leftRows.map Grid.ofRows
private theorem box36647_5_gram479_left_eq : splitChild? row36647Orientation.signs box36647_5_gram479_run0 0 0 4 5 (145725307807677) false = box36647_5_gram479_left := by decide +kernel

private def box36647_5_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram479_run0 0 0 4 5 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram479_right : Option (Grid 11) := box36647_5_gram479_rightRows.map Grid.ofRows
private theorem box36647_5_gram479_right_eq : splitChild? row36647Orientation.signs box36647_5_gram479_run0 0 0 4 5 (145725307807677) true = box36647_5_gram479_right := by decide +kernel

private def box36647_5_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram479_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_5_gram480_run0 : Option (Grid 11) := box36647_5_gram480_run0Rows.map Grid.ofRows
private theorem box36647_5_gram480_run0_eq : (box36647_5_gram479_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_5_gram480_run0 := by decide +kernel

private theorem box36647_5_gram480_run : box36647_5_gram479_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_5_gram480_run0 :=
  box36647_5_gram480_run0_eq

private def box36647_5_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram480_run0 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram480_left : Option (Grid 11) := box36647_5_gram480_leftRows.map Grid.ofRows
private theorem box36647_5_gram480_left_eq : splitChild? row36647Orientation.signs box36647_5_gram480_run0 0 0 4 6 (-43582074770383) false = box36647_5_gram480_left := by decide +kernel

private def box36647_5_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram480_run0 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram480_right : Option (Grid 11) := box36647_5_gram480_rightRows.map Grid.ofRows
private theorem box36647_5_gram480_right_eq : splitChild? row36647Orientation.signs box36647_5_gram480_run0 0 0 4 6 (-43582074770383) true = box36647_5_gram480_right := by decide +kernel

private def box36647_5_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram480_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194))).map Grid.toRows)
private def box36647_5_gram481_run0 : Option (Grid 11) := box36647_5_gram481_run0Rows.map Grid.ofRows
private theorem box36647_5_gram481_run0_eq : (box36647_5_gram480_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194)) = box36647_5_gram481_run0 := by decide +kernel

private theorem box36647_5_gram481_run : box36647_5_gram480_left.bind (run row36647Orientation.signs 6 0xa054a462425142a621a66194) = box36647_5_gram481_run0 :=
  box36647_5_gram481_run0_eq

def box36647_5_gram481 : Tree 11 := .close 6 0xa054a462425142a621a66194
private theorem box36647_5_gram481_checked : box36647_5_gram481.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram480_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram481_run (by decide +kernel)

private def box36647_5_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram480_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541))).map Grid.toRows)
private def box36647_5_gram482_run0 : Option (Grid 11) := box36647_5_gram482_run0Rows.map Grid.ofRows
private theorem box36647_5_gram482_run0_eq : (box36647_5_gram480_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541)) = box36647_5_gram482_run0 := by decide +kernel

private theorem box36647_5_gram482_run : box36647_5_gram480_right.bind (run row36647Orientation.signs 4 0x42a6a465a2656541) = box36647_5_gram482_run0 :=
  box36647_5_gram482_run0_eq

def box36647_5_gram482 : Tree 11 := .close 4 0x42a6a465a2656541
private theorem box36647_5_gram482_checked : box36647_5_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram480_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram482_run (by decide +kernel)

def box36647_5_gram480 : Tree 11 := .split 4 0x425121a661949154 4 6 (-43582074770383) box36647_5_gram481 box36647_5_gram482
private theorem box36647_5_gram480_checked : box36647_5_gram480.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram479_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram480_run box36647_5_gram480_left_eq box36647_5_gram480_right_eq box36647_5_gram481_checked box36647_5_gram482_checked

private def box36647_5_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram479_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504140515041915440519541504161949154954142a69154a45140519541))).map Grid.toRows)
private def box36647_5_gram483_run0 : Option (Grid 11) := box36647_5_gram483_run0Rows.map Grid.ofRows
private theorem box36647_5_gram483_run0_eq : (box36647_5_gram479_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504140515041915440519541504161949154954142a69154a45140519541)) = box36647_5_gram483_run0 := by decide +kernel

private def box36647_5_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram483_run0.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041405150419154405195415041))).map Grid.toRows)
private def box36647_5_gram483_run8 : Option (Grid 11) := box36647_5_gram483_run8Rows.map Grid.ofRows
private theorem box36647_5_gram483_run8_eq : (box36647_5_gram483_run0.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041405150419154405195415041)) = box36647_5_gram483_run8 := by decide +kernel

private def box36647_5_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram483_run8.bind (run row36647Orientation.signs 5 0x42512150504140515041))).map Grid.toRows)
private def box36647_5_gram483_run16 : Option (Grid 11) := box36647_5_gram483_run16Rows.map Grid.ofRows
private theorem box36647_5_gram483_run16_eq : (box36647_5_gram483_run8.bind (run row36647Orientation.signs 5 0x42512150504140515041)) = box36647_5_gram483_run16 := by decide +kernel

private theorem box36647_5_gram483_run : box36647_5_gram479_right.bind (run row36647Orientation.signs 21 0x425121505041405150414051504140515041915440519541504161949154954142a69154a45140519541) = box36647_5_gram483_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x425121505041405150414051504140515041915440519541504161949154954142a69154a45140519541 box36647_5_gram483_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x4251215050414051504140515041405150419154405195415041 box36647_5_gram483_run8_eq (box36647_5_gram483_run16_eq))

private def box36647_5_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram483_run16 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram483_left : Option (Grid 11) := box36647_5_gram483_leftRows.map Grid.ofRows
private theorem box36647_5_gram483_left_eq : splitChild? row36647Orientation.signs box36647_5_gram483_run16 0 0 4 6 (-43582074770383) false = box36647_5_gram483_left := by decide +kernel

private def box36647_5_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram483_run16 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram483_right : Option (Grid 11) := box36647_5_gram483_rightRows.map Grid.ofRows
private theorem box36647_5_gram483_right_eq : splitChild? row36647Orientation.signs box36647_5_gram483_run16 0 0 4 6 (-43582074770383) true = box36647_5_gram483_right := by decide +kernel

private def box36647_5_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram483_left.bind (run row36647Orientation.signs 8 0xa054a462a264425121505042425121505042425140512150504242512150504242a6))).map Grid.toRows)
private def box36647_5_gram484_run0 : Option (Grid 11) := box36647_5_gram484_run0Rows.map Grid.ofRows
private theorem box36647_5_gram484_run0_eq : (box36647_5_gram483_left.bind (run row36647Orientation.signs 8 0xa054a462a264425121505042425121505042425140512150504242512150504242a6)) = box36647_5_gram484_run0 := by decide +kernel

private def box36647_5_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram484_run0.bind (run row36647Orientation.signs 8 0xa054a462a264425121505042425121505042))).map Grid.toRows)
private def box36647_5_gram484_run8 : Option (Grid 11) := box36647_5_gram484_run8Rows.map Grid.ofRows
private theorem box36647_5_gram484_run8_eq : (box36647_5_gram484_run0.bind (run row36647Orientation.signs 8 0xa054a462a264425121505042425121505042)) = box36647_5_gram484_run8 := by decide +kernel

private def box36647_5_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram484_run8.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_5_gram484_run16 : Option (Grid 11) := box36647_5_gram484_run16Rows.map Grid.ofRows
private theorem box36647_5_gram484_run16_eq : (box36647_5_gram484_run8.bind (run row36647Orientation.signs 1 0xa054)) = box36647_5_gram484_run16 := by decide +kernel

private theorem box36647_5_gram484_run : box36647_5_gram483_left.bind (run row36647Orientation.signs 17 0xa054a462a264425121505042425121505042425140512150504242512150504242a6) = box36647_5_gram484_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa054a462a264425121505042425121505042425140512150504242512150504242a6 box36647_5_gram484_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa054a462a264425121505042425121505042 box36647_5_gram484_run8_eq (box36647_5_gram484_run16_eq))

def box36647_5_gram484 : Tree 11 := .close 17 0xa054a462a264425121505042425121505042425140512150504242512150504242a6
private theorem box36647_5_gram484_checked : box36647_5_gram484.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram483_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram484_run (by decide +kernel)

private def box36647_5_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram483_right.bind (run row36647Orientation.signs 8 0x524154a642a621a664a5a465a26565a461a46194a264a46261526541))).map Grid.toRows)
private def box36647_5_gram485_run0 : Option (Grid 11) := box36647_5_gram485_run0Rows.map Grid.ofRows
private theorem box36647_5_gram485_run0_eq : (box36647_5_gram483_right.bind (run row36647Orientation.signs 8 0x524154a642a621a664a5a465a26565a461a46194a264a46261526541)) = box36647_5_gram485_run0 := by decide +kernel

private def box36647_5_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram485_run0.bind (run row36647Orientation.signs 6 0x524154a642a621a664a5a465))).map Grid.toRows)
private def box36647_5_gram485_run8 : Option (Grid 11) := box36647_5_gram485_run8Rows.map Grid.ofRows
private theorem box36647_5_gram485_run8_eq : (box36647_5_gram485_run0.bind (run row36647Orientation.signs 6 0x524154a642a621a664a5a465)) = box36647_5_gram485_run8 := by decide +kernel

private theorem box36647_5_gram485_run : box36647_5_gram483_right.bind (run row36647Orientation.signs 14 0x524154a642a621a664a5a465a26565a461a46194a264a46261526541) = box36647_5_gram485_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x524154a642a621a664a5a465a26565a461a46194a264a46261526541 box36647_5_gram485_run0_eq (box36647_5_gram485_run8_eq)

def box36647_5_gram485 : Tree 11 := .close 14 0x524154a642a621a664a5a465a26565a461a46194a264a46261526541
private theorem box36647_5_gram485_checked : box36647_5_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram483_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram485_run (by decide +kernel)

def box36647_5_gram483 : Tree 11 := .split 21 0x425121505041405150414051504140515041915440519541504161949154954142a69154a45140519541 4 6 (-43582074770383) box36647_5_gram484 box36647_5_gram485
private theorem box36647_5_gram483_checked : box36647_5_gram483.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram479_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram483_run box36647_5_gram483_left_eq box36647_5_gram483_right_eq box36647_5_gram484_checked box36647_5_gram485_checked

def box36647_5_gram479 : Tree 11 := .split 2 0x61a5a265 4 5 (145725307807677) box36647_5_gram480 box36647_5_gram483
private theorem box36647_5_gram479_checked : box36647_5_gram479.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram478_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram479_run box36647_5_gram479_left_eq box36647_5_gram479_right_eq box36647_5_gram480_checked box36647_5_gram483_checked

private theorem box36647_5_gram486_run : box36647_5_gram478_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram478_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram478_right

private def box36647_5_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram478_right 0 0 4 5 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram486_left : Option (Grid 11) := box36647_5_gram486_leftRows.map Grid.ofRows
private theorem box36647_5_gram486_left_eq : splitChild? row36647Orientation.signs box36647_5_gram478_right 0 0 4 5 (145725307807677) false = box36647_5_gram486_left := by decide +kernel

private def box36647_5_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram478_right 0 0 4 5 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram486_right : Option (Grid 11) := box36647_5_gram486_rightRows.map Grid.ofRows
private theorem box36647_5_gram486_right_eq : splitChild? row36647Orientation.signs box36647_5_gram478_right 0 0 4 5 (145725307807677) true = box36647_5_gram486_right := by decide +kernel

private theorem box36647_5_gram487_run : box36647_5_gram486_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram486_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram486_left

private def box36647_5_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram486_left 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram487_left : Option (Grid 11) := box36647_5_gram487_leftRows.map Grid.ofRows
private theorem box36647_5_gram487_left_eq : splitChild? row36647Orientation.signs box36647_5_gram486_left 0 0 4 6 (-43582074770383) false = box36647_5_gram487_left := by decide +kernel

private def box36647_5_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram486_left 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram487_right : Option (Grid 11) := box36647_5_gram487_rightRows.map Grid.ofRows
private theorem box36647_5_gram487_right_eq : splitChild? row36647Orientation.signs box36647_5_gram486_left 0 0 4 6 (-43582074770383) true = box36647_5_gram487_right := by decide +kernel

private def box36647_5_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram487_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_5_gram488_run0 : Option (Grid 11) := box36647_5_gram488_run0Rows.map Grid.ofRows
private theorem box36647_5_gram488_run0_eq : (box36647_5_gram487_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_5_gram488_run0 := by decide +kernel

private theorem box36647_5_gram488_run : box36647_5_gram487_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_5_gram488_run0 :=
  box36647_5_gram488_run0_eq

private def box36647_5_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram488_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram488_left : Option (Grid 11) := box36647_5_gram488_leftRows.map Grid.ofRows
private theorem box36647_5_gram488_left_eq : splitChild? row36647Orientation.signs box36647_5_gram488_run0 0 0 5 6 (145725307807677) false = box36647_5_gram488_left := by decide +kernel

private def box36647_5_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram488_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram488_right : Option (Grid 11) := box36647_5_gram488_rightRows.map Grid.ofRows
private theorem box36647_5_gram488_right_eq : splitChild? row36647Orientation.signs box36647_5_gram488_run0 0 0 5 6 (145725307807677) true = box36647_5_gram488_right := by decide +kernel

private def box36647_5_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram488_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a2656194956464526542425121a6615242a621a5a265))).map Grid.toRows)
private def box36647_5_gram489_run0 : Option (Grid 11) := box36647_5_gram489_run0Rows.map Grid.ofRows
private theorem box36647_5_gram489_run0_eq : (box36647_5_gram488_left.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a2656194956464526542425121a6615242a621a5a265)) = box36647_5_gram489_run0 := by decide +kernel

private def box36647_5_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram489_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a26561949564))).map Grid.toRows)
private def box36647_5_gram489_run8 : Option (Grid 11) := box36647_5_gram489_run8Rows.map Grid.ofRows
private theorem box36647_5_gram489_run8_eq : (box36647_5_gram489_run0.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a26561949564)) = box36647_5_gram489_run8 := by decide +kernel

private def box36647_5_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram489_run8.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a4526452))).map Grid.toRows)
private def box36647_5_gram489_run16 : Option (Grid 11) := box36647_5_gram489_run16Rows.map Grid.ofRows
private theorem box36647_5_gram489_run16_eq : (box36647_5_gram489_run8.bind (run row36647Orientation.signs 8 0x6542425142a621a6a265619491545462a4526452)) = box36647_5_gram489_run16 := by decide +kernel

private def box36647_5_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram489_run16.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram489_run24 : Option (Grid 11) := box36647_5_gram489_run24Rows.map Grid.ofRows
private theorem box36647_5_gram489_run24_eq : (box36647_5_gram489_run16.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram489_run24 := by decide +kernel

private theorem box36647_5_gram489_run : box36647_5_gram488_left.bind (run row36647Orientation.signs 26 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a2656194956464526542425121a6615242a621a5a265) = box36647_5_gram489_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a2656194956464526542425121a6615242a621a5a265 box36647_5_gram489_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a26561949564 box36647_5_gram489_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425142a621a6a265619491545462a4526452 box36647_5_gram489_run16_eq (box36647_5_gram489_run24_eq)))

def box36647_5_gram489 : Tree 11 := .close 26 0x6542425142a621a6a265619491545462a452645261526542425142a621a6a2656194956464526542425121a6615242a621a5a265
private theorem box36647_5_gram489_checked : box36647_5_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram488_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram489_run (by decide +kernel)

private def box36647_5_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram488_right.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297927676947462506260524251429621a5a26550627652))).map Grid.toRows)
private def box36647_5_gram490_run0 : Option (Grid 11) := box36647_5_gram490_run0Rows.map Grid.ofRows
private theorem box36647_5_gram490_run0_eq : (box36647_5_gram488_right.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297927676947462506260524251429621a5a26550627652)) = box36647_5_gram490_run0 := by decide +kernel

private def box36647_5_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram490_run0.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297927676947462))).map Grid.toRows)
private def box36647_5_gram490_run8 : Option (Grid 11) := box36647_5_gram490_run8Rows.map Grid.ofRows
private theorem box36647_5_gram490_run8_eq : (box36647_5_gram490_run0.bind (run row36647Orientation.signs 8 0x7642425121504276769464727462506260524297927676947462)) = box36647_5_gram490_run8 := by decide +kernel

private def box36647_5_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram490_run8.bind (run row36647Orientation.signs 5 0x76424251215042767694))).map Grid.toRows)
private def box36647_5_gram490_run16 : Option (Grid 11) := box36647_5_gram490_run16Rows.map Grid.ofRows
private theorem box36647_5_gram490_run16_eq : (box36647_5_gram490_run8.bind (run row36647Orientation.signs 5 0x76424251215042767694)) = box36647_5_gram490_run16 := by decide +kernel

private theorem box36647_5_gram490_run : box36647_5_gram488_right.bind (run row36647Orientation.signs 21 0x7642425121504276769464727462506260524297927676947462506260524251429621a5a26550627652) = box36647_5_gram490_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x7642425121504276769464727462506260524297927676947462506260524251429621a5a26550627652 box36647_5_gram490_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x7642425121504276769464727462506260524297927676947462 box36647_5_gram490_run8_eq (box36647_5_gram490_run16_eq))

def box36647_5_gram490 : Tree 11 := .close 21 0x7642425121504276769464727462506260524297927676947462506260524251429621a5a26550627652
private theorem box36647_5_gram490_checked : box36647_5_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram488_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram490_run (by decide +kernel)

def box36647_5_gram488 : Tree 11 := .split 3 0x619491549564 5 6 (145725307807677) box36647_5_gram489 box36647_5_gram490
private theorem box36647_5_gram488_checked : box36647_5_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram487_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram488_run box36647_5_gram488_left_eq box36647_5_gram488_right_eq box36647_5_gram489_checked box36647_5_gram490_checked

private theorem box36647_5_gram491_run : box36647_5_gram487_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram487_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram487_right

private def box36647_5_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram487_right 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram491_left : Option (Grid 11) := box36647_5_gram491_leftRows.map Grid.ofRows
private theorem box36647_5_gram491_left_eq : splitChild? row36647Orientation.signs box36647_5_gram487_right 0 0 5 6 (145725307807677) false = box36647_5_gram491_left := by decide +kernel

private def box36647_5_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram487_right 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram491_right : Option (Grid 11) := box36647_5_gram491_rightRows.map Grid.ofRows
private theorem box36647_5_gram491_right_eq : splitChild? row36647Orientation.signs box36647_5_gram487_right 0 0 5 6 (145725307807677) true = box36647_5_gram491_right := by decide +kernel

private def box36647_5_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram491_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_5_gram492_run0 : Option (Grid 11) := box36647_5_gram492_run0Rows.map Grid.ofRows
private theorem box36647_5_gram492_run0_eq : (box36647_5_gram491_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_5_gram492_run0 := by decide +kernel

private theorem box36647_5_gram492_run : box36647_5_gram491_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_5_gram492_run0 :=
  box36647_5_gram492_run0_eq

def box36647_5_gram492 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_5_gram492_checked : box36647_5_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram491_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram492_run (by decide +kernel)

private def box36647_5_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram491_right.bind (run row36647Orientation.signs 8 0x429692767642425142a621a5a2657652))).map Grid.toRows)
private def box36647_5_gram493_run0 : Option (Grid 11) := box36647_5_gram493_run0Rows.map Grid.ofRows
private theorem box36647_5_gram493_run0_eq : (box36647_5_gram491_right.bind (run row36647Orientation.signs 8 0x429692767642425142a621a5a2657652)) = box36647_5_gram493_run0 := by decide +kernel

private theorem box36647_5_gram493_run : box36647_5_gram491_right.bind (run row36647Orientation.signs 8 0x429692767642425142a621a5a2657652) = box36647_5_gram493_run0 :=
  box36647_5_gram493_run0_eq

def box36647_5_gram493 : Tree 11 := .close 8 0x429692767642425142a621a5a2657652
private theorem box36647_5_gram493_checked : box36647_5_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram491_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram493_run (by decide +kernel)

def box36647_5_gram491 : Tree 11 := .split 0 0x0 5 6 (145725307807677) box36647_5_gram492 box36647_5_gram493
private theorem box36647_5_gram491_checked : box36647_5_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram487_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram491_run box36647_5_gram491_left_eq box36647_5_gram491_right_eq box36647_5_gram492_checked box36647_5_gram493_checked

def box36647_5_gram487 : Tree 11 := .split 0 0x0 4 6 (-43582074770383) box36647_5_gram488 box36647_5_gram491
private theorem box36647_5_gram487_checked : box36647_5_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram486_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram487_run box36647_5_gram487_left_eq box36647_5_gram487_right_eq box36647_5_gram488_checked box36647_5_gram491_checked

private def box36647_5_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram486_right.bind (run row36647Orientation.signs 8 0x74514251215091549541504191544051954150419154a451405195415041))).map Grid.toRows)
private def box36647_5_gram494_run0 : Option (Grid 11) := box36647_5_gram494_run0Rows.map Grid.ofRows
private theorem box36647_5_gram494_run0_eq : (box36647_5_gram486_right.bind (run row36647Orientation.signs 8 0x74514251215091549541504191544051954150419154a451405195415041)) = box36647_5_gram494_run0 := by decide +kernel

private def box36647_5_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram494_run0.bind (run row36647Orientation.signs 7 0x7451425121509154954150419154))).map Grid.toRows)
private def box36647_5_gram494_run8 : Option (Grid 11) := box36647_5_gram494_run8Rows.map Grid.ofRows
private theorem box36647_5_gram494_run8_eq : (box36647_5_gram494_run0.bind (run row36647Orientation.signs 7 0x7451425121509154954150419154)) = box36647_5_gram494_run8 := by decide +kernel

private theorem box36647_5_gram494_run : box36647_5_gram486_right.bind (run row36647Orientation.signs 15 0x74514251215091549541504191544051954150419154a451405195415041) = box36647_5_gram494_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x74514251215091549541504191544051954150419154a451405195415041 box36647_5_gram494_run0_eq (box36647_5_gram494_run8_eq)

private def box36647_5_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram494_run8 0 0 4 6 (-43582074770383) false).map Grid.toRows)
private def box36647_5_gram494_left : Option (Grid 11) := box36647_5_gram494_leftRows.map Grid.ofRows
private theorem box36647_5_gram494_left_eq : splitChild? row36647Orientation.signs box36647_5_gram494_run8 0 0 4 6 (-43582074770383) false = box36647_5_gram494_left := by decide +kernel

private def box36647_5_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram494_run8 0 0 4 6 (-43582074770383) true).map Grid.toRows)
private def box36647_5_gram494_right : Option (Grid 11) := box36647_5_gram494_rightRows.map Grid.ofRows
private theorem box36647_5_gram494_right_eq : splitChild? row36647Orientation.signs box36647_5_gram494_run8 0 0 4 6 (-43582074770383) true = box36647_5_gram494_right := by decide +kernel

private def box36647_5_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram494_left.bind (run row36647Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box36647_5_gram495_run0 : Option (Grid 11) := box36647_5_gram495_run0Rows.map Grid.ofRows
private theorem box36647_5_gram495_run0_eq : (box36647_5_gram494_left.bind (run row36647Orientation.signs 2 0x6194a964)) = box36647_5_gram495_run0 := by decide +kernel

private theorem box36647_5_gram495_run : box36647_5_gram494_left.bind (run row36647Orientation.signs 2 0x6194a964) = box36647_5_gram495_run0 :=
  box36647_5_gram495_run0_eq

private def box36647_5_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram495_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram495_left : Option (Grid 11) := box36647_5_gram495_leftRows.map Grid.ofRows
private theorem box36647_5_gram495_left_eq : splitChild? row36647Orientation.signs box36647_5_gram495_run0 0 0 5 6 (145725307807677) false = box36647_5_gram495_left := by decide +kernel

private def box36647_5_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram495_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram495_right : Option (Grid 11) := box36647_5_gram495_rightRows.map Grid.ofRows
private theorem box36647_5_gram495_right_eq : splitChild? row36647Orientation.signs box36647_5_gram495_run0 0 0 5 6 (145725307807677) true = box36647_5_gram495_right := by decide +kernel

private def box36647_5_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram495_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_5_gram496_run0 : Option (Grid 11) := box36647_5_gram496_run0Rows.map Grid.ofRows
private theorem box36647_5_gram496_run0_eq : (box36647_5_gram495_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_5_gram496_run0 := by decide +kernel

private theorem box36647_5_gram496_run : box36647_5_gram495_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_5_gram496_run0 :=
  box36647_5_gram496_run0_eq

private def box36647_5_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram496_run0 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram496_left : Option (Grid 11) := box36647_5_gram496_leftRows.map Grid.ofRows
private theorem box36647_5_gram496_left_eq : splitChild? row36647Orientation.signs box36647_5_gram496_run0 0 0 4 5 (171261116067000) false = box36647_5_gram496_left := by decide +kernel

private def box36647_5_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram496_run0 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram496_right : Option (Grid 11) := box36647_5_gram496_rightRows.map Grid.ofRows
private theorem box36647_5_gram496_right_eq : splitChild? row36647Orientation.signs box36647_5_gram496_run0 0 0 4 5 (171261116067000) true = box36647_5_gram496_right := by decide +kernel

private def box36647_5_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram496_left.bind (run row36647Orientation.signs 8 0x41a661a46194916491546452615265424251))).map Grid.toRows)
private def box36647_5_gram497_run0 : Option (Grid 11) := box36647_5_gram497_run0Rows.map Grid.ofRows
private theorem box36647_5_gram497_run0_eq : (box36647_5_gram496_left.bind (run row36647Orientation.signs 8 0x41a661a46194916491546452615265424251)) = box36647_5_gram497_run0 := by decide +kernel

private def box36647_5_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram497_run0.bind (run row36647Orientation.signs 1 0x41a6))).map Grid.toRows)
private def box36647_5_gram497_run8 : Option (Grid 11) := box36647_5_gram497_run8Rows.map Grid.ofRows
private theorem box36647_5_gram497_run8_eq : (box36647_5_gram497_run0.bind (run row36647Orientation.signs 1 0x41a6)) = box36647_5_gram497_run8 := by decide +kernel

private theorem box36647_5_gram497_run : box36647_5_gram496_left.bind (run row36647Orientation.signs 9 0x41a661a46194916491546452615265424251) = box36647_5_gram497_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x41a661a46194916491546452615265424251 box36647_5_gram497_run0_eq (box36647_5_gram497_run8_eq)

def box36647_5_gram497 : Tree 11 := .close 9 0x41a661a46194916491546452615265424251
private theorem box36647_5_gram497_checked : box36647_5_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram496_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram497_run (by decide +kernel)

private def box36647_5_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram496_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_5_gram498_run0 : Option (Grid 11) := box36647_5_gram498_run0Rows.map Grid.ofRows
private theorem box36647_5_gram498_run0_eq : (box36647_5_gram496_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_5_gram498_run0 := by decide +kernel

private theorem box36647_5_gram498_run : box36647_5_gram496_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_5_gram498_run0 :=
  box36647_5_gram498_run0_eq

def box36647_5_gram498 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_5_gram498_checked : box36647_5_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram496_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram498_run (by decide +kernel)

def box36647_5_gram496 : Tree 11 := .split 3 0x42a6a2656152 4 5 (171261116067000) box36647_5_gram497 box36647_5_gram498
private theorem box36647_5_gram496_checked : box36647_5_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram495_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram496_run box36647_5_gram496_left_eq box36647_5_gram496_right_eq box36647_5_gram497_checked box36647_5_gram498_checked

private def box36647_5_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram495_right.bind (run row36647Orientation.signs 8 0x4276429692a191a4915471a2954195a69276a265915495627652))).map Grid.toRows)
private def box36647_5_gram499_run0 : Option (Grid 11) := box36647_5_gram499_run0Rows.map Grid.ofRows
private theorem box36647_5_gram499_run0_eq : (box36647_5_gram495_right.bind (run row36647Orientation.signs 8 0x4276429692a191a4915471a2954195a69276a265915495627652)) = box36647_5_gram499_run0 := by decide +kernel

private def box36647_5_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram499_run0.bind (run row36647Orientation.signs 5 0x4276429692a191a49154))).map Grid.toRows)
private def box36647_5_gram499_run8 : Option (Grid 11) := box36647_5_gram499_run8Rows.map Grid.ofRows
private theorem box36647_5_gram499_run8_eq : (box36647_5_gram499_run0.bind (run row36647Orientation.signs 5 0x4276429692a191a49154)) = box36647_5_gram499_run8 := by decide +kernel

private theorem box36647_5_gram499_run : box36647_5_gram495_right.bind (run row36647Orientation.signs 13 0x4276429692a191a4915471a2954195a69276a265915495627652) = box36647_5_gram499_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4276429692a191a4915471a2954195a69276a265915495627652 box36647_5_gram499_run0_eq (box36647_5_gram499_run8_eq)

private def box36647_5_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram499_run8 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram499_left : Option (Grid 11) := box36647_5_gram499_leftRows.map Grid.ofRows
private theorem box36647_5_gram499_left_eq : splitChild? row36647Orientation.signs box36647_5_gram499_run8 0 0 4 5 (171261116067000) false = box36647_5_gram499_left := by decide +kernel

private def box36647_5_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram499_run8 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram499_right : Option (Grid 11) := box36647_5_gram499_rightRows.map Grid.ofRows
private theorem box36647_5_gram499_right_eq : splitChild? row36647Orientation.signs box36647_5_gram499_run8 0 0 4 5 (171261116067000) true = box36647_5_gram499_right := by decide +kernel

private def box36647_5_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram499_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251))).map Grid.toRows)
private def box36647_5_gram500_run0 : Option (Grid 11) := box36647_5_gram500_run0Rows.map Grid.ofRows
private theorem box36647_5_gram500_run0_eq : (box36647_5_gram499_left.bind (run row36647Orientation.signs 8 0xa172a7627642425121a4a264715474624251)) = box36647_5_gram500_run0 := by decide +kernel

private def box36647_5_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram500_run0.bind (run row36647Orientation.signs 1 0xa172))).map Grid.toRows)
private def box36647_5_gram500_run8 : Option (Grid 11) := box36647_5_gram500_run8Rows.map Grid.ofRows
private theorem box36647_5_gram500_run8_eq : (box36647_5_gram500_run0.bind (run row36647Orientation.signs 1 0xa172)) = box36647_5_gram500_run8 := by decide +kernel

private theorem box36647_5_gram500_run : box36647_5_gram499_left.bind (run row36647Orientation.signs 9 0xa172a7627642425121a4a264715474624251) = box36647_5_gram500_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa172a7627642425121a4a264715474624251 box36647_5_gram500_run0_eq (box36647_5_gram500_run8_eq)

def box36647_5_gram500 : Tree 11 := .close 9 0xa172a7627642425121a4a264715474624251
private theorem box36647_5_gram500_checked : box36647_5_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram499_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram500_run (by decide +kernel)

private def box36647_5_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram499_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451))).map Grid.toRows)
private def box36647_5_gram501_run0 : Option (Grid 11) := box36647_5_gram501_run0Rows.map Grid.ofRows
private theorem box36647_5_gram501_run0_eq : (box36647_5_gram499_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451)) = box36647_5_gram501_run0 := by decide +kernel

private def box36647_5_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram501_run0.bind (run row36647Orientation.signs 1 0xa264))).map Grid.toRows)
private def box36647_5_gram501_run8 : Option (Grid 11) := box36647_5_gram501_run8Rows.map Grid.ofRows
private theorem box36647_5_gram501_run8_eq : (box36647_5_gram501_run0.bind (run row36647Orientation.signs 1 0xa264)) = box36647_5_gram501_run8 := by decide +kernel

private theorem box36647_5_gram501_run : box36647_5_gram499_right.bind (run row36647Orientation.signs 9 0xa264a254a45242a1a27121a47154a4517451) = box36647_5_gram501_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa264a254a45242a1a27121a47154a4517451 box36647_5_gram501_run0_eq (box36647_5_gram501_run8_eq)

def box36647_5_gram501 : Tree 11 := .close 9 0xa264a254a45242a1a27121a47154a4517451
private theorem box36647_5_gram501_checked : box36647_5_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram499_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram501_run (by decide +kernel)

def box36647_5_gram499 : Tree 11 := .split 13 0x4276429692a191a4915471a2954195a69276a265915495627652 4 5 (171261116067000) box36647_5_gram500 box36647_5_gram501
private theorem box36647_5_gram499_checked : box36647_5_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram495_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram499_run box36647_5_gram499_left_eq box36647_5_gram499_right_eq box36647_5_gram500_checked box36647_5_gram501_checked

def box36647_5_gram495 : Tree 11 := .split 2 0x6194a964 5 6 (145725307807677) box36647_5_gram496 box36647_5_gram499
private theorem box36647_5_gram495_checked : box36647_5_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram494_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram495_run box36647_5_gram495_left_eq box36647_5_gram495_right_eq box36647_5_gram496_checked box36647_5_gram499_checked

private def box36647_5_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram494_right.bind (run row36647Orientation.signs 5 0x61949154954191549564))).map Grid.toRows)
private def box36647_5_gram502_run0 : Option (Grid 11) := box36647_5_gram502_run0Rows.map Grid.ofRows
private theorem box36647_5_gram502_run0_eq : (box36647_5_gram494_right.bind (run row36647Orientation.signs 5 0x61949154954191549564)) = box36647_5_gram502_run0 := by decide +kernel

private theorem box36647_5_gram502_run : box36647_5_gram494_right.bind (run row36647Orientation.signs 5 0x61949154954191549564) = box36647_5_gram502_run0 :=
  box36647_5_gram502_run0_eq

private def box36647_5_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram502_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
private def box36647_5_gram502_left : Option (Grid 11) := box36647_5_gram502_leftRows.map Grid.ofRows
private theorem box36647_5_gram502_left_eq : splitChild? row36647Orientation.signs box36647_5_gram502_run0 0 0 5 6 (145725307807677) false = box36647_5_gram502_left := by decide +kernel

private def box36647_5_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram502_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
private def box36647_5_gram502_right : Option (Grid 11) := box36647_5_gram502_rightRows.map Grid.ofRows
private theorem box36647_5_gram502_right_eq : splitChild? row36647Orientation.signs box36647_5_gram502_run0 0 0 5 6 (145725307807677) true = box36647_5_gram502_right := by decide +kernel

private def box36647_5_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram502_left.bind (run row36647Orientation.signs 8 0x654254a1a461425142a621a6a2656152))).map Grid.toRows)
private def box36647_5_gram503_run0 : Option (Grid 11) := box36647_5_gram503_run0Rows.map Grid.ofRows
private theorem box36647_5_gram503_run0_eq : (box36647_5_gram502_left.bind (run row36647Orientation.signs 8 0x654254a1a461425142a621a6a2656152)) = box36647_5_gram503_run0 := by decide +kernel

private theorem box36647_5_gram503_run : box36647_5_gram502_left.bind (run row36647Orientation.signs 8 0x654254a1a461425142a621a6a2656152) = box36647_5_gram503_run0 :=
  box36647_5_gram503_run0_eq

def box36647_5_gram503 : Tree 11 := .close 8 0x654254a1a461425142a621a6a2656152
private theorem box36647_5_gram503_checked : box36647_5_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram502_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram503_run (by decide +kernel)

private def box36647_5_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram502_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a26442a6a2657652))).map Grid.toRows)
private def box36647_5_gram504_run0 : Option (Grid 11) := box36647_5_gram504_run0Rows.map Grid.ofRows
private theorem box36647_5_gram504_run0_eq : (box36647_5_gram502_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a26442a6a2657652)) = box36647_5_gram504_run0 := by decide +kernel

private def box36647_5_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram504_run0.bind (run row36647Orientation.signs 4 0x76527642654242a1))).map Grid.toRows)
private def box36647_5_gram504_run8 : Option (Grid 11) := box36647_5_gram504_run8Rows.map Grid.ofRows
private theorem box36647_5_gram504_run8_eq : (box36647_5_gram504_run0.bind (run row36647Orientation.signs 4 0x76527642654242a1)) = box36647_5_gram504_run8 := by decide +kernel

private theorem box36647_5_gram504_run : box36647_5_gram502_right.bind (run row36647Orientation.signs 12 0x76527642654242a14251427642a521a4a26442a6a2657652) = box36647_5_gram504_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x76527642654242a14251427642a521a4a26442a6a2657652 box36647_5_gram504_run0_eq (box36647_5_gram504_run8_eq)

def box36647_5_gram504 : Tree 11 := .close 12 0x76527642654242a14251427642a521a4a26442a6a2657652
private theorem box36647_5_gram504_checked : box36647_5_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram502_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram504_run (by decide +kernel)

def box36647_5_gram502 : Tree 11 := .split 5 0x61949154954191549564 5 6 (145725307807677) box36647_5_gram503 box36647_5_gram504
private theorem box36647_5_gram502_checked : box36647_5_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram494_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram502_run box36647_5_gram502_left_eq box36647_5_gram502_right_eq box36647_5_gram503_checked box36647_5_gram504_checked

def box36647_5_gram494 : Tree 11 := .split 15 0x74514251215091549541504191544051954150419154a451405195415041 4 6 (-43582074770383) box36647_5_gram495 box36647_5_gram502
private theorem box36647_5_gram494_checked : box36647_5_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram486_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram494_run box36647_5_gram494_left_eq box36647_5_gram494_right_eq box36647_5_gram495_checked box36647_5_gram502_checked

def box36647_5_gram486 : Tree 11 := .split 0 0x0 4 5 (145725307807677) box36647_5_gram487 box36647_5_gram494
private theorem box36647_5_gram486_checked : box36647_5_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram478_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram486_run box36647_5_gram486_left_eq box36647_5_gram486_right_eq box36647_5_gram487_checked box36647_5_gram494_checked

def box36647_5_gram478 : Tree 11 := .split 0 0x0 5 6 (94653691289030) box36647_5_gram479 box36647_5_gram486
theorem box36647_5_gram478_checked : box36647_5_gram478.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram336_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram478_run box36647_5_gram478_left_eq box36647_5_gram478_right_eq box36647_5_gram479_checked box36647_5_gram486_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

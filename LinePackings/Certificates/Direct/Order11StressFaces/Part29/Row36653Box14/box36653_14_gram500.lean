module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram499_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram500_run0 : Option (Grid 11) := box36653_14_gram500_run0Rows.map Grid.ofRows
private theorem box36653_14_gram500_run0_eq : (box36653_14_gram499_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram500_run0 := by decide +kernel

private theorem box36653_14_gram500_run : box36653_14_gram499_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram500_run0 :=
  box36653_14_gram500_run0_eq

private def box36653_14_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram500_run0 0 0 0 8 (151352488492470) false).map Grid.toRows)
private def box36653_14_gram500_left : Option (Grid 11) := box36653_14_gram500_leftRows.map Grid.ofRows
private theorem box36653_14_gram500_left_eq : splitChild? row36653Orientation.signs box36653_14_gram500_run0 0 0 0 8 (151352488492470) false = box36653_14_gram500_left := by decide +kernel

private def box36653_14_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram500_run0 0 0 0 8 (151352488492470) true).map Grid.toRows)
private def box36653_14_gram500_right : Option (Grid 11) := box36653_14_gram500_rightRows.map Grid.ofRows
private theorem box36653_14_gram500_right_eq : splitChild? row36653Orientation.signs box36653_14_gram500_run0 0 0 0 8 (151352488492470) true = box36653_14_gram500_right := by decide +kernel

private def box36653_14_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram500_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_14_gram501_run0 : Option (Grid 11) := box36653_14_gram501_run0Rows.map Grid.ofRows
private theorem box36653_14_gram501_run0_eq : (box36653_14_gram500_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_14_gram501_run0 := by decide +kernel

private theorem box36653_14_gram501_run : box36653_14_gram500_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_14_gram501_run0 :=
  box36653_14_gram501_run0_eq

private def box36653_14_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram501_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram501_left : Option (Grid 11) := box36653_14_gram501_leftRows.map Grid.ofRows
private theorem box36653_14_gram501_left_eq : splitChild? row36653Orientation.signs box36653_14_gram501_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram501_left := by decide +kernel

private def box36653_14_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram501_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram501_right : Option (Grid 11) := box36653_14_gram501_rightRows.map Grid.ofRows
private theorem box36653_14_gram501_right_eq : splitChild? row36653Orientation.signs box36653_14_gram501_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram501_right := by decide +kernel

private def box36653_14_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram501_left.bind (run row36653Orientation.signs 4 0xa051a15454a882a5))).map Grid.toRows)
private def box36653_14_gram502_run0 : Option (Grid 11) := box36653_14_gram502_run0Rows.map Grid.ofRows
private theorem box36653_14_gram502_run0_eq : (box36653_14_gram501_left.bind (run row36653Orientation.signs 4 0xa051a15454a882a5)) = box36653_14_gram502_run0 := by decide +kernel

private theorem box36653_14_gram502_run : box36653_14_gram501_left.bind (run row36653Orientation.signs 4 0xa051a15454a882a5) = box36653_14_gram502_run0 :=
  box36653_14_gram502_run0_eq

private def box36653_14_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram502_run0 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram502_left : Option (Grid 11) := box36653_14_gram502_leftRows.map Grid.ofRows
private theorem box36653_14_gram502_left_eq : splitChild? row36653Orientation.signs box36653_14_gram502_run0 0 0 0 5 (126695877778564) false = box36653_14_gram502_left := by decide +kernel

private def box36653_14_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram502_run0 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram502_right : Option (Grid 11) := box36653_14_gram502_rightRows.map Grid.ofRows
private theorem box36653_14_gram502_right_eq : splitChild? row36653Orientation.signs box36653_14_gram502_run0 0 0 0 5 (126695877778564) true = box36653_14_gram502_right := by decide +kernel

private def box36653_14_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram502_left.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_14_gram503_run0 : Option (Grid 11) := box36653_14_gram503_run0Rows.map Grid.ofRows
private theorem box36653_14_gram503_run0_eq : (box36653_14_gram502_left.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_14_gram503_run0 := by decide +kernel

private theorem box36653_14_gram503_run : box36653_14_gram502_left.bind (run row36653Orientation.signs 2 0x81502150) = box36653_14_gram503_run0 :=
  box36653_14_gram503_run0_eq

private def box36653_14_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram503_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram503_left : Option (Grid 11) := box36653_14_gram503_leftRows.map Grid.ofRows
private theorem box36653_14_gram503_left_eq : splitChild? row36653Orientation.signs box36653_14_gram503_run0 0 0 0 8 (126695877778564) false = box36653_14_gram503_left := by decide +kernel

private def box36653_14_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram503_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram503_right : Option (Grid 11) := box36653_14_gram503_rightRows.map Grid.ofRows
private theorem box36653_14_gram503_right_eq : splitChild? row36653Orientation.signs box36653_14_gram503_run0 0 0 0 8 (126695877778564) true = box36653_14_gram503_right := by decide +kernel

private def box36653_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram503_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210))).map Grid.toRows)
private def box36653_14_gram504_run0 : Option (Grid 11) := box36653_14_gram504_run0Rows.map Grid.ofRows
private theorem box36653_14_gram504_run0_eq : (box36653_14_gram503_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210)) = box36653_14_gram504_run0 := by decide +kernel

private theorem box36653_14_gram504_run : box36653_14_gram503_left.bind (run row36653Orientation.signs 5 0xa054a052a28531808210) = box36653_14_gram504_run0 :=
  box36653_14_gram504_run0_eq

private def box36653_14_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram504_run0 0 0 5 8 (-176009099206376) false).map Grid.toRows)
private def box36653_14_gram504_left : Option (Grid 11) := box36653_14_gram504_leftRows.map Grid.ofRows
private theorem box36653_14_gram504_left_eq : splitChild? row36653Orientation.signs box36653_14_gram504_run0 0 0 5 8 (-176009099206376) false = box36653_14_gram504_left := by decide +kernel

private def box36653_14_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram504_run0 0 0 5 8 (-176009099206376) true).map Grid.toRows)
private def box36653_14_gram504_right : Option (Grid 11) := box36653_14_gram504_rightRows.map Grid.ofRows
private theorem box36653_14_gram504_right_eq : splitChild? row36653Orientation.signs box36653_14_gram504_run0 0 0 5 8 (-176009099206376) true = box36653_14_gram504_right := by decide +kernel

private def box36653_14_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram504_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a48254a154a054a083a360a340541042104085a0836052a321658031808150))).map Grid.toRows)
private def box36653_14_gram505_run0 : Option (Grid 11) := box36653_14_gram505_run0Rows.map Grid.ofRows
private theorem box36653_14_gram505_run0_eq : (box36653_14_gram504_left.bind (run row36653Orientation.signs 8 0xa520a210a28550a48254a154a054a083a360a340541042104085a0836052a321658031808150)) = box36653_14_gram505_run0 := by decide +kernel

private def box36653_14_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram505_run0.bind (run row36653Orientation.signs 8 0xa520a210a28550a48254a154a054a083a360a3405410))).map Grid.toRows)
private def box36653_14_gram505_run8 : Option (Grid 11) := box36653_14_gram505_run8Rows.map Grid.ofRows
private theorem box36653_14_gram505_run8_eq : (box36653_14_gram505_run0.bind (run row36653Orientation.signs 8 0xa520a210a28550a48254a154a054a083a360a3405410)) = box36653_14_gram505_run8 := by decide +kernel

private def box36653_14_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram505_run8.bind (run row36653Orientation.signs 3 0xa520a210a285))).map Grid.toRows)
private def box36653_14_gram505_run16 : Option (Grid 11) := box36653_14_gram505_run16Rows.map Grid.ofRows
private theorem box36653_14_gram505_run16_eq : (box36653_14_gram505_run8.bind (run row36653Orientation.signs 3 0xa520a210a285)) = box36653_14_gram505_run16 := by decide +kernel

private theorem box36653_14_gram505_run : box36653_14_gram504_left.bind (run row36653Orientation.signs 19 0xa520a210a28550a48254a154a054a083a360a340541042104085a0836052a321658031808150) = box36653_14_gram505_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa520a210a28550a48254a154a054a083a360a340541042104085a0836052a321658031808150 box36653_14_gram505_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa520a210a28550a48254a154a054a083a360a3405410 box36653_14_gram505_run8_eq (box36653_14_gram505_run16_eq))

def box36653_14_gram505 : Tree 11 := .close 19 0xa520a210a28550a48254a154a054a083a360a340541042104085a0836052a321658031808150
private theorem box36653_14_gram505_checked : box36653_14_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram504_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram505_run (by decide +kernel)

private def box36653_14_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram504_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a0836052a32165a8a685a285))).map Grid.toRows)
private def box36653_14_gram506_run0 : Option (Grid 11) := box36653_14_gram506_run0Rows.map Grid.ofRows
private theorem box36653_14_gram506_run0_eq : (box36653_14_gram504_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a0836052a32165a8a685a285)) = box36653_14_gram506_run0 := by decide +kernel

private def box36653_14_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram506_run0.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_14_gram506_run8 : Option (Grid 11) := box36653_14_gram506_run8Rows.map Grid.ofRows
private theorem box36653_14_gram506_run8_eq : (box36653_14_gram506_run0.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_14_gram506_run8 := by decide +kernel

private theorem box36653_14_gram506_run : box36653_14_gram504_right.bind (run row36653Orientation.signs 11 0xa450541040a5a083a360a0836052a32165a8a685a285) = box36653_14_gram506_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a360a0836052a32165a8a685a285 box36653_14_gram506_run0_eq (box36653_14_gram506_run8_eq)

def box36653_14_gram506 : Tree 11 := .close 11 0xa450541040a5a083a360a0836052a32165a8a685a285
private theorem box36653_14_gram506_checked : box36653_14_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram504_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram506_run (by decide +kernel)

def box36653_14_gram504 : Tree 11 := .split 5 0xa054a052a28531808210 5 8 (-176009099206376) box36653_14_gram505 box36653_14_gram506
private theorem box36653_14_gram504_checked : box36653_14_gram504.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram503_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram504_run box36653_14_gram504_left_eq box36653_14_gram504_right_eq box36653_14_gram505_checked box36653_14_gram506_checked

private def box36653_14_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram503_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a054a083a0526052a34243804210a285408565808210))).map Grid.toRows)
private def box36653_14_gram507_run0 : Option (Grid 11) := box36653_14_gram507_run0Rows.map Grid.ofRows
private theorem box36653_14_gram507_run0_eq : (box36653_14_gram503_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a054a083a0526052a34243804210a285408565808210)) = box36653_14_gram507_run0 := by decide +kernel

private def box36653_14_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram507_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a054a083a052))).map Grid.toRows)
private def box36653_14_gram507_run8 : Option (Grid 11) := box36653_14_gram507_run8Rows.map Grid.ofRows
private theorem box36653_14_gram507_run8_eq : (box36653_14_gram507_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a054a083a052)) = box36653_14_gram507_run8 := by decide +kernel

private theorem box36653_14_gram507_run : box36653_14_gram503_right.bind (run row36653Orientation.signs 16 0xa450541040a5a083a360a054a083a0526052a34243804210a285408565808210) = box36653_14_gram507_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa450541040a5a083a360a054a083a0526052a34243804210a285408565808210 box36653_14_gram507_run0_eq (box36653_14_gram507_run8_eq)

def box36653_14_gram507 : Tree 11 := .close 16 0xa450541040a5a083a360a054a083a0526052a34243804210a285408565808210
private theorem box36653_14_gram507_checked : box36653_14_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram503_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram507_run (by decide +kernel)

def box36653_14_gram503 : Tree 11 := .split 2 0x81502150 0 8 (126695877778564) box36653_14_gram504 box36653_14_gram507
private theorem box36653_14_gram503_checked : box36653_14_gram503.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram502_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram503_run box36653_14_gram503_left_eq box36653_14_gram503_right_eq box36653_14_gram504_checked box36653_14_gram507_checked

private def box36653_14_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram502_right.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685a0546450652054104085605240516580))).map Grid.toRows)
private def box36653_14_gram508_run0 : Option (Grid 11) := box36653_14_gram508_run0Rows.map Grid.ofRows
private theorem box36653_14_gram508_run0_eq : (box36653_14_gram502_right.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685a0546450652054104085605240516580)) = box36653_14_gram508_run0 := by decide +kernel

private def box36653_14_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram508_run0.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685))).map Grid.toRows)
private def box36653_14_gram508_run8 : Option (Grid 11) := box36653_14_gram508_run8Rows.map Grid.ofRows
private theorem box36653_14_gram508_run8_eq : (box36653_14_gram508_run0.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685)) = box36653_14_gram508_run8 := by decide +kernel

private def box36653_14_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram508_run8.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0))).map Grid.toRows)
private def box36653_14_gram508_run16 : Option (Grid 11) := box36653_14_gram508_run16Rows.map Grid.ofRows
private theorem box36653_14_gram508_run16_eq : (box36653_14_gram508_run8.bind (run row36653Orientation.signs 8 0xa650a640652050a4a083605265a054a0)) = box36653_14_gram508_run16 := by decide +kernel

private theorem box36653_14_gram508_run : box36653_14_gram502_right.bind (run row36653Orientation.signs 24 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685a0546450652054104085605240516580) = box36653_14_gram508_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685a0546450652054104085605240516580 box36653_14_gram508_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685 box36653_14_gram508_run8_eq (box36653_14_gram508_run16_eq))

def box36653_14_gram508 : Tree 11 := .close 24 0xa650a640652050a4a083605265a054a0a360a450a6405410a083a3604086a685a0546450652054104085605240516580
private theorem box36653_14_gram508_checked : box36653_14_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram502_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram508_run (by decide +kernel)

def box36653_14_gram502 : Tree 11 := .split 4 0xa051a15454a882a5 0 5 (126695877778564) box36653_14_gram503 box36653_14_gram508
private theorem box36653_14_gram502_checked : box36653_14_gram502.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram501_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram502_run box36653_14_gram502_left_eq box36653_14_gram502_right_eq box36653_14_gram503_checked box36653_14_gram508_checked

private theorem box36653_14_gram509_run : box36653_14_gram501_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram501_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram501_right

private def box36653_14_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram501_right 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram509_left : Option (Grid 11) := box36653_14_gram509_leftRows.map Grid.ofRows
private theorem box36653_14_gram509_left_eq : splitChild? row36653Orientation.signs box36653_14_gram501_right 0 0 0 5 (126695877778564) false = box36653_14_gram509_left := by decide +kernel

private def box36653_14_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram501_right 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram509_right : Option (Grid 11) := box36653_14_gram509_rightRows.map Grid.ofRows
private theorem box36653_14_gram509_right_eq : splitChild? row36653Orientation.signs box36653_14_gram501_right 0 0 0 5 (126695877778564) true = box36653_14_gram509_right := by decide +kernel

private def box36653_14_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram509_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram510_run0 : Option (Grid 11) := box36653_14_gram510_run0Rows.map Grid.ofRows
private theorem box36653_14_gram510_run0_eq : (box36653_14_gram509_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram510_run0 := by decide +kernel

private theorem box36653_14_gram510_run : box36653_14_gram509_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram510_run0 :=
  box36653_14_gram510_run0_eq

private def box36653_14_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram510_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram510_left : Option (Grid 11) := box36653_14_gram510_leftRows.map Grid.ofRows
private theorem box36653_14_gram510_left_eq : splitChild? row36653Orientation.signs box36653_14_gram510_run0 0 0 0 8 (126695877778564) false = box36653_14_gram510_left := by decide +kernel

private def box36653_14_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram510_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram510_right : Option (Grid 11) := box36653_14_gram510_rightRows.map Grid.ofRows
private theorem box36653_14_gram510_right_eq : splitChild? row36653Orientation.signs box36653_14_gram510_run0 0 0 0 8 (126695877778564) true = box36653_14_gram510_right := by decide +kernel

private def box36653_14_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram510_left.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_14_gram511_run0 : Option (Grid 11) := box36653_14_gram511_run0Rows.map Grid.ofRows
private theorem box36653_14_gram511_run0_eq : (box36653_14_gram510_left.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_14_gram511_run0 := by decide +kernel

private theorem box36653_14_gram511_run : box36653_14_gram510_left.bind (run row36653Orientation.signs 2 0x82108150) = box36653_14_gram511_run0 :=
  box36653_14_gram511_run0_eq

private def box36653_14_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram511_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram511_left : Option (Grid 11) := box36653_14_gram511_leftRows.map Grid.ofRows
private theorem box36653_14_gram511_left_eq : splitChild? row36653Orientation.signs box36653_14_gram511_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram511_left := by decide +kernel

private def box36653_14_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram511_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram511_right : Option (Grid 11) := box36653_14_gram511_rightRows.map Grid.ofRows
private theorem box36653_14_gram511_right_eq : splitChild? row36653Orientation.signs box36653_14_gram511_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram511_right := by decide +kernel

private def box36653_14_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram511_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150))).map Grid.toRows)
private def box36653_14_gram512_run0 : Option (Grid 11) := box36653_14_gram512_run0Rows.map Grid.ofRows
private theorem box36653_14_gram512_run0_eq : (box36653_14_gram511_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150)) = box36653_14_gram512_run0 := by decide +kernel

private theorem box36653_14_gram512_run : box36653_14_gram511_left.bind (run row36653Orientation.signs 6 0xa052a285a154821054a88150) = box36653_14_gram512_run0 :=
  box36653_14_gram512_run0_eq

private def box36653_14_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram512_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram512_left : Option (Grid 11) := box36653_14_gram512_leftRows.map Grid.ofRows
private theorem box36653_14_gram512_left_eq : splitChild? row36653Orientation.signs box36653_14_gram512_run0 0 0 0 5 (114367572421611) false = box36653_14_gram512_left := by decide +kernel

private def box36653_14_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram512_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram512_right : Option (Grid 11) := box36653_14_gram512_rightRows.map Grid.ofRows
private theorem box36653_14_gram512_right_eq : splitChild? row36653Orientation.signs box36653_14_gram512_run0 0 0 0 5 (114367572421611) true = box36653_14_gram512_right := by decide +kernel

private def box36653_14_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram512_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a120a085a05231802150))).map Grid.toRows)
private def box36653_14_gram513_run0 : Option (Grid 11) := box36653_14_gram513_run0Rows.map Grid.ofRows
private theorem box36653_14_gram513_run0_eq : (box36653_14_gram512_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a120a085a05231802150)) = box36653_14_gram513_run0 := by decide +kernel

private theorem box36653_14_gram513_run : box36653_14_gram512_left.bind (run row36653Orientation.signs 8 0x80a5a083a321a120a085a05231802150) = box36653_14_gram513_run0 :=
  box36653_14_gram513_run0_eq

def box36653_14_gram513 : Tree 11 := .close 8 0x80a5a083a321a120a085a05231802150
private theorem box36653_14_gram513_checked : box36653_14_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram512_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram513_run (by decide +kernel)

private def box36653_14_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram512_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a08360524051a32165803180825081502150))).map Grid.toRows)
private def box36653_14_gram514_run0 : Option (Grid 11) := box36653_14_gram514_run0Rows.map Grid.ofRows
private theorem box36653_14_gram514_run0_eq : (box36653_14_gram512_right.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a08360524051a32165803180825081502150)) = box36653_14_gram514_run0 := by decide +kernel

private def box36653_14_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram514_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a083))).map Grid.toRows)
private def box36653_14_gram514_run8 : Option (Grid 11) := box36653_14_gram514_run8Rows.map Grid.ofRows
private theorem box36653_14_gram514_run8_eq : (box36653_14_gram514_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a083)) = box36653_14_gram514_run8 := by decide +kernel

private def box36653_14_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram514_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a32154804380))).map Grid.toRows)
private def box36653_14_gram514_run16 : Option (Grid 11) := box36653_14_gram514_run16Rows.map Grid.ofRows
private theorem box36653_14_gram514_run16_eq : (box36653_14_gram514_run8.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a32154804380)) = box36653_14_gram514_run16 := by decide +kernel

private def box36653_14_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram514_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320))).map Grid.toRows)
private def box36653_14_gram514_run24 : Option (Grid 11) := box36653_14_gram514_run24Rows.map Grid.ofRows
private theorem box36653_14_gram514_run24_eq : (box36653_14_gram514_run16.bind (run row36653Orientation.signs 8 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320)) = box36653_14_gram514_run24 := by decide +kernel

private def box36653_14_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram514_run24.bind (run row36653Orientation.signs 6 0xa450541040a5a08340a2a342))).map Grid.toRows)
private def box36653_14_gram514_run32 : Option (Grid 11) := box36653_14_gram514_run32Rows.map Grid.ofRows
private theorem box36653_14_gram514_run32_eq : (box36653_14_gram514_run24.bind (run row36653Orientation.signs 6 0xa450541040a5a08340a2a342)) = box36653_14_gram514_run32 := by decide +kernel

private theorem box36653_14_gram514_run : box36653_14_gram512_right.bind (run row36653Orientation.signs 38 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a08360524051a32165803180825081502150) = box36653_14_gram514_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a08360524051a32165803180825081502150 box36653_14_gram514_run0_eq (run_from_eq row36653Orientation.signs 8 22 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a083 box36653_14_gram514_run8_eq (run_from_eq row36653Orientation.signs 8 14 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a32154804380 box36653_14_gram514_run16_eq (run_from_eq row36653Orientation.signs 8 6 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320 box36653_14_gram514_run24_eq (box36653_14_gram514_run32_eq))))

def box36653_14_gram514 : Tree 11 := .close 38 0xa450541040a5a08340a2a3425431315053a84286a083a32164a05320a120a685a285a154a083a321548043803260a120821042103210a2854085a08360524051a32165803180825081502150
private theorem box36653_14_gram514_checked : box36653_14_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram512_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram514_run (by decide +kernel)

def box36653_14_gram512 : Tree 11 := .split 6 0xa052a285a154821054a88150 0 5 (114367572421611) box36653_14_gram513 box36653_14_gram514
private theorem box36653_14_gram512_checked : box36653_14_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram511_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram512_run box36653_14_gram512_left_eq box36653_14_gram512_right_eq box36653_14_gram513_checked box36653_14_gram514_checked

private def box36653_14_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram511_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_14_gram515_run0 : Option (Grid 11) := box36653_14_gram515_run0Rows.map Grid.ofRows
private theorem box36653_14_gram515_run0_eq : (box36653_14_gram511_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_14_gram515_run0 := by decide +kernel

private theorem box36653_14_gram515_run : box36653_14_gram511_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_14_gram515_run0 :=
  box36653_14_gram515_run0_eq

private def box36653_14_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram515_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram515_left : Option (Grid 11) := box36653_14_gram515_leftRows.map Grid.ofRows
private theorem box36653_14_gram515_left_eq : splitChild? row36653Orientation.signs box36653_14_gram515_run0 0 0 0 5 (114367572421611) false = box36653_14_gram515_left := by decide +kernel

private def box36653_14_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram515_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram515_right : Option (Grid 11) := box36653_14_gram515_rightRows.map Grid.ofRows
private theorem box36653_14_gram515_right_eq : splitChild? row36653Orientation.signs box36653_14_gram515_run0 0 0 0 5 (114367572421611) true = box36653_14_gram515_right := by decide +kernel

private def box36653_14_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram515_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150))).map Grid.toRows)
private def box36653_14_gram516_run0 : Option (Grid 11) := box36653_14_gram516_run0Rows.map Grid.ofRows
private theorem box36653_14_gram516_run0_eq : (box36653_14_gram515_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150)) = box36653_14_gram516_run0 := by decide +kernel

private theorem box36653_14_gram516_run : box36653_14_gram515_left.bind (run row36653Orientation.signs 8 0xa083a321a180a085a052318081502150) = box36653_14_gram516_run0 :=
  box36653_14_gram516_run0_eq

def box36653_14_gram516 : Tree 11 := .close 8 0xa083a321a180a085a052318081502150
private theorem box36653_14_gram516_checked : box36653_14_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram515_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram516_run (by decide +kernel)

private def box36653_14_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram515_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a3215380532082103210a185318081502150))).map Grid.toRows)
private def box36653_14_gram517_run0 : Option (Grid 11) := box36653_14_gram517_run0Rows.map Grid.ofRows
private theorem box36653_14_gram517_run0_eq : (box36653_14_gram515_right.bind (run row36653Orientation.signs 8 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a3215380532082103210a185318081502150)) = box36653_14_gram517_run0 := by decide +kernel

private def box36653_14_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram517_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a321))).map Grid.toRows)
private def box36653_14_gram517_run8 : Option (Grid 11) := box36653_14_gram517_run8Rows.map Grid.ofRows
private theorem box36653_14_gram517_run8_eq : (box36653_14_gram517_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a321)) = box36653_14_gram517_run8 := by decide +kernel

private def box36653_14_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram517_run8.bind (run row36653Orientation.signs 7 0xa085a08350838053a051a3218530))).map Grid.toRows)
private def box36653_14_gram517_run16 : Option (Grid 11) := box36653_14_gram517_run16Rows.map Grid.ofRows
private theorem box36653_14_gram517_run16_eq : (box36653_14_gram517_run8.bind (run row36653Orientation.signs 7 0xa085a08350838053a051a3218530)) = box36653_14_gram517_run16 := by decide +kernel

private theorem box36653_14_gram517_run : box36653_14_gram515_right.bind (run row36653Orientation.signs 23 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a3215380532082103210a185318081502150) = box36653_14_gram517_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a3215380532082103210a185318081502150 box36653_14_gram517_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a321 box36653_14_gram517_run8_eq (box36653_14_gram517_run16_eq))

def box36653_14_gram517 : Tree 11 := .close 23 0xa085a08350838053a051a3218530a12053a8a083a321a120a285a083a3215380532082103210a185318081502150
private theorem box36653_14_gram517_checked : box36653_14_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram515_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram517_run (by decide +kernel)

def box36653_14_gram515 : Tree 11 := .split 2 0xa052a285 0 5 (114367572421611) box36653_14_gram516 box36653_14_gram517
private theorem box36653_14_gram515_checked : box36653_14_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram511_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram515_run box36653_14_gram515_left_eq box36653_14_gram515_right_eq box36653_14_gram516_checked box36653_14_gram517_checked

def box36653_14_gram511 : Tree 11 := .split 2 0x82108150 5 8 (-126695877778564) box36653_14_gram512 box36653_14_gram515
private theorem box36653_14_gram511_checked : box36653_14_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram510_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram511_run box36653_14_gram511_left_eq box36653_14_gram511_right_eq box36653_14_gram512_checked box36653_14_gram515_checked

private def box36653_14_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram510_right.bind (run row36653Orientation.signs 4 0x6052658282108150))).map Grid.toRows)
private def box36653_14_gram518_run0 : Option (Grid 11) := box36653_14_gram518_run0Rows.map Grid.ofRows
private theorem box36653_14_gram518_run0_eq : (box36653_14_gram510_right.bind (run row36653Orientation.signs 4 0x6052658282108150)) = box36653_14_gram518_run0 := by decide +kernel

private theorem box36653_14_gram518_run : box36653_14_gram510_right.bind (run row36653Orientation.signs 4 0x6052658282108150) = box36653_14_gram518_run0 :=
  box36653_14_gram518_run0_eq

private def box36653_14_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram518_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram518_left : Option (Grid 11) := box36653_14_gram518_leftRows.map Grid.ofRows
private theorem box36653_14_gram518_left_eq : splitChild? row36653Orientation.signs box36653_14_gram518_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram518_left := by decide +kernel

private def box36653_14_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram518_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram518_right : Option (Grid 11) := box36653_14_gram518_rightRows.map Grid.ofRows
private theorem box36653_14_gram518_right_eq : splitChild? row36653Orientation.signs box36653_14_gram518_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram518_right := by decide +kernel

private def box36653_14_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram518_left.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_14_gram519_run0 : Option (Grid 11) := box36653_14_gram519_run0Rows.map Grid.ofRows
private theorem box36653_14_gram519_run0_eq : (box36653_14_gram518_left.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_14_gram519_run0 := by decide +kernel

private theorem box36653_14_gram519_run : box36653_14_gram518_left.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_14_gram519_run0 :=
  box36653_14_gram519_run0_eq

private def box36653_14_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram519_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram519_left : Option (Grid 11) := box36653_14_gram519_leftRows.map Grid.ofRows
private theorem box36653_14_gram519_left_eq : splitChild? row36653Orientation.signs box36653_14_gram519_run0 0 0 0 5 (114367572421611) false = box36653_14_gram519_left := by decide +kernel

private def box36653_14_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram519_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram519_right : Option (Grid 11) := box36653_14_gram519_rightRows.map Grid.ofRows
private theorem box36653_14_gram519_right_eq : splitChild? row36653Orientation.signs box36653_14_gram519_run0 0 0 0 5 (114367572421611) true = box36653_14_gram519_right := by decide +kernel

private def box36653_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram519_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321a685a28565828210a1545480318081502150))).map Grid.toRows)
private def box36653_14_gram520_run0 : Option (Grid 11) := box36653_14_gram520_run0Rows.map Grid.ofRows
private theorem box36653_14_gram520_run0_eq : (box36653_14_gram519_left.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321a685a28565828210a1545480318081502150)) = box36653_14_gram520_run0 := by decide +kernel

private def box36653_14_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram520_run0.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321a685))).map Grid.toRows)
private def box36653_14_gram520_run8 : Option (Grid 11) := box36653_14_gram520_run8Rows.map Grid.ofRows
private theorem box36653_14_gram520_run8_eq : (box36653_14_gram520_run0.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a0836052a321a685)) = box36653_14_gram520_run8 := by decide +kernel

private def box36653_14_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram520_run8.bind (run row36653Orientation.signs 1 0x3250))).map Grid.toRows)
private def box36653_14_gram520_run16 : Option (Grid 11) := box36653_14_gram520_run16Rows.map Grid.ofRows
private theorem box36653_14_gram520_run16_eq : (box36653_14_gram520_run8.bind (run row36653Orientation.signs 1 0x3250)) = box36653_14_gram520_run16 := by decide +kernel

private theorem box36653_14_gram520_run : box36653_14_gram519_left.bind (run row36653Orientation.signs 17 0x3250532053a832a8a360a0836052a321a685a28565828210a1545480318081502150) = box36653_14_gram520_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x3250532053a832a8a360a0836052a321a685a28565828210a1545480318081502150 box36653_14_gram520_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x3250532053a832a8a360a0836052a321a685 box36653_14_gram520_run8_eq (box36653_14_gram520_run16_eq))

def box36653_14_gram520 : Tree 11 := .close 17 0x3250532053a832a8a360a0836052a321a685a28565828210a1545480318081502150
private theorem box36653_14_gram520_checked : box36653_14_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram519_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram520_run (by decide +kernel)

private def box36653_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram519_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a3216580318081502150))).map Grid.toRows)
private def box36653_14_gram521_run0 : Option (Grid 11) := box36653_14_gram521_run0Rows.map Grid.ofRows
private theorem box36653_14_gram521_run0_eq : (box36653_14_gram519_right.bind (run row36653Orientation.signs 8 0x3250532053a832a8a360a685a0836052a3216580318081502150)) = box36653_14_gram521_run0 := by decide +kernel

private def box36653_14_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram521_run0.bind (run row36653Orientation.signs 5 0x3250532053a832a8a360))).map Grid.toRows)
private def box36653_14_gram521_run8 : Option (Grid 11) := box36653_14_gram521_run8Rows.map Grid.ofRows
private theorem box36653_14_gram521_run8_eq : (box36653_14_gram521_run0.bind (run row36653Orientation.signs 5 0x3250532053a832a8a360)) = box36653_14_gram521_run8 := by decide +kernel

private theorem box36653_14_gram521_run : box36653_14_gram519_right.bind (run row36653Orientation.signs 13 0x3250532053a832a8a360a685a0836052a3216580318081502150) = box36653_14_gram521_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3250532053a832a8a360a685a0836052a3216580318081502150 box36653_14_gram521_run0_eq (box36653_14_gram521_run8_eq)

def box36653_14_gram521 : Tree 11 := .close 13 0x3250532053a832a8a360a685a0836052a3216580318081502150
private theorem box36653_14_gram521_checked : box36653_14_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram519_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram521_run (by decide +kernel)

def box36653_14_gram519 : Tree 11 := .split 2 0xa052a285 0 5 (114367572421611) box36653_14_gram520 box36653_14_gram521
private theorem box36653_14_gram519_checked : box36653_14_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram518_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram519_run box36653_14_gram519_left_eq box36653_14_gram519_right_eq box36653_14_gram520_checked box36653_14_gram521_checked

private def box36653_14_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram518_right.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_14_gram522_run0 : Option (Grid 11) := box36653_14_gram522_run0Rows.map Grid.ofRows
private theorem box36653_14_gram522_run0_eq : (box36653_14_gram518_right.bind (run row36653Orientation.signs 1 0x3180)) = box36653_14_gram522_run0 := by decide +kernel

private theorem box36653_14_gram522_run : box36653_14_gram518_right.bind (run row36653Orientation.signs 1 0x3180) = box36653_14_gram522_run0 :=
  box36653_14_gram522_run0_eq

private def box36653_14_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram522_run0 0 0 0 5 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram522_left : Option (Grid 11) := box36653_14_gram522_leftRows.map Grid.ofRows
private theorem box36653_14_gram522_left_eq : splitChild? row36653Orientation.signs box36653_14_gram522_run0 0 0 0 5 (114367572421611) false = box36653_14_gram522_left := by decide +kernel

private def box36653_14_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram522_run0 0 0 0 5 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram522_right : Option (Grid 11) := box36653_14_gram522_rightRows.map Grid.ofRows
private theorem box36653_14_gram522_right_eq : splitChild? row36653Orientation.signs box36653_14_gram522_run0 0 0 0 5 (114367572421611) true = box36653_14_gram522_right := by decide +kernel

private def box36653_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram522_left.bind (run row36653Orientation.signs 8 0x835053a8a321a285a185538031805360815021505310))).map Grid.toRows)
private def box36653_14_gram523_run0 : Option (Grid 11) := box36653_14_gram523_run0Rows.map Grid.ofRows
private theorem box36653_14_gram523_run0_eq : (box36653_14_gram522_left.bind (run row36653Orientation.signs 8 0x835053a8a321a285a185538031805360815021505310)) = box36653_14_gram523_run0 := by decide +kernel

private def box36653_14_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram523_run0.bind (run row36653Orientation.signs 3 0x835053a8a321))).map Grid.toRows)
private def box36653_14_gram523_run8 : Option (Grid 11) := box36653_14_gram523_run8Rows.map Grid.ofRows
private theorem box36653_14_gram523_run8_eq : (box36653_14_gram523_run0.bind (run row36653Orientation.signs 3 0x835053a8a321)) = box36653_14_gram523_run8 := by decide +kernel

private theorem box36653_14_gram523_run : box36653_14_gram522_left.bind (run row36653Orientation.signs 11 0x835053a8a321a285a185538031805360815021505310) = box36653_14_gram523_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x835053a8a321a285a185538031805360815021505310 box36653_14_gram523_run0_eq (box36653_14_gram523_run8_eq)

def box36653_14_gram523 : Tree 11 := .close 11 0x835053a8a321a285a185538031805360815021505310
private theorem box36653_14_gram523_checked : box36653_14_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram522_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram523_run (by decide +kernel)

private def box36653_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram522_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210a285a185605240513180825081502150))).map Grid.toRows)
private def box36653_14_gram524_run0 : Option (Grid 11) := box36653_14_gram524_run0Rows.map Grid.ofRows
private theorem box36653_14_gram524_run0_eq : (box36653_14_gram522_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210a285a185605240513180825081502150)) = box36653_14_gram524_run0 := by decide +kernel

private def box36653_14_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram524_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210))).map Grid.toRows)
private def box36653_14_gram524_run8 : Option (Grid 11) := box36653_14_gram524_run8Rows.map Grid.ofRows
private theorem box36653_14_gram524_run8_eq : (box36653_14_gram524_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210)) = box36653_14_gram524_run8 := by decide +kernel

private def box36653_14_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram524_run8.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052))).map Grid.toRows)
private def box36653_14_gram524_run16 : Option (Grid 11) := box36653_14_gram524_run16Rows.map Grid.ofRows
private theorem box36653_14_gram524_run16_eq : (box36653_14_gram524_run8.bind (run row36653Orientation.signs 8 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052)) = box36653_14_gram524_run16 := by decide +kernel

private def box36653_14_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram524_run16.bind (run row36653Orientation.signs 5 0x30a880a5a085a054a083))).map Grid.toRows)
private def box36653_14_gram524_run24 : Option (Grid 11) := box36653_14_gram524_run24Rows.map Grid.ofRows
private theorem box36653_14_gram524_run24_eq : (box36653_14_gram524_run16.bind (run row36653Orientation.signs 5 0x30a880a5a085a054a083)) = box36653_14_gram524_run24 := by decide +kernel

private theorem box36653_14_gram524_run : box36653_14_gram522_right.bind (run row36653Orientation.signs 29 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210a285a185605240513180825081502150) = box36653_14_gram524_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210a285a185605240513180825081502150 box36653_14_gram524_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210 box36653_14_gram524_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052 box36653_14_gram524_run16_eq (box36653_14_gram524_run24_eq)))

def box36653_14_gram524 : Tree 11 := .close 29 0x30a880a5a085a054a083a35154313150a12053a8a285a083a052a3215380438053603260532082103210a285a185605240513180825081502150
private theorem box36653_14_gram524_checked : box36653_14_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram522_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram524_run (by decide +kernel)

def box36653_14_gram522 : Tree 11 := .split 1 0x3180 0 5 (114367572421611) box36653_14_gram523 box36653_14_gram524
private theorem box36653_14_gram522_checked : box36653_14_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram518_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram522_run box36653_14_gram522_left_eq box36653_14_gram522_right_eq box36653_14_gram523_checked box36653_14_gram524_checked

def box36653_14_gram518 : Tree 11 := .split 4 0x6052658282108150 5 8 (-126695877778564) box36653_14_gram519 box36653_14_gram522
private theorem box36653_14_gram518_checked : box36653_14_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram510_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram518_run box36653_14_gram518_left_eq box36653_14_gram518_right_eq box36653_14_gram519_checked box36653_14_gram522_checked

def box36653_14_gram510 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram511 box36653_14_gram518
private theorem box36653_14_gram510_checked : box36653_14_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram509_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram510_run box36653_14_gram510_left_eq box36653_14_gram510_right_eq box36653_14_gram511_checked box36653_14_gram518_checked

private def box36653_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram509_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_14_gram525_run0 : Option (Grid 11) := box36653_14_gram525_run0Rows.map Grid.ofRows
private theorem box36653_14_gram525_run0_eq : (box36653_14_gram509_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_14_gram525_run0 := by decide +kernel

private theorem box36653_14_gram525_run : box36653_14_gram509_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_14_gram525_run0 :=
  box36653_14_gram525_run0_eq

private def box36653_14_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram525_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram525_left : Option (Grid 11) := box36653_14_gram525_leftRows.map Grid.ofRows
private theorem box36653_14_gram525_left_eq : splitChild? row36653Orientation.signs box36653_14_gram525_run0 0 0 0 8 (126695877778564) false = box36653_14_gram525_left := by decide +kernel

private def box36653_14_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram525_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram525_right : Option (Grid 11) := box36653_14_gram525_rightRows.map Grid.ofRows
private theorem box36653_14_gram525_right_eq : splitChild? row36653Orientation.signs box36653_14_gram525_run0 0 0 0 8 (126695877778564) true = box36653_14_gram525_right := by decide +kernel

private theorem box36653_14_gram526_run : box36653_14_gram525_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram525_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram525_left

private def box36653_14_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram525_left 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram526_left : Option (Grid 11) := box36653_14_gram526_leftRows.map Grid.ofRows
private theorem box36653_14_gram526_left_eq : splitChild? row36653Orientation.signs box36653_14_gram525_left 0 0 5 8 (-126695877778564) false = box36653_14_gram526_left := by decide +kernel

private def box36653_14_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram525_left 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram526_right : Option (Grid 11) := box36653_14_gram526_rightRows.map Grid.ofRows
private theorem box36653_14_gram526_right_eq : splitChild? row36653Orientation.signs box36653_14_gram525_left 0 0 5 8 (-126695877778564) true = box36653_14_gram526_right := by decide +kernel

private def box36653_14_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram526_left.bind (run row36653Orientation.signs 8 0xa052a285532082103210a15460526580548031808150))).map Grid.toRows)
private def box36653_14_gram527_run0 : Option (Grid 11) := box36653_14_gram527_run0Rows.map Grid.ofRows
private theorem box36653_14_gram527_run0_eq : (box36653_14_gram526_left.bind (run row36653Orientation.signs 8 0xa052a285532082103210a15460526580548031808150)) = box36653_14_gram527_run0 := by decide +kernel

private def box36653_14_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram527_run0.bind (run row36653Orientation.signs 3 0xa052a2855320))).map Grid.toRows)
private def box36653_14_gram527_run8 : Option (Grid 11) := box36653_14_gram527_run8Rows.map Grid.ofRows
private theorem box36653_14_gram527_run8_eq : (box36653_14_gram527_run0.bind (run row36653Orientation.signs 3 0xa052a2855320)) = box36653_14_gram527_run8 := by decide +kernel

private theorem box36653_14_gram527_run : box36653_14_gram526_left.bind (run row36653Orientation.signs 11 0xa052a285532082103210a15460526580548031808150) = box36653_14_gram527_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa052a285532082103210a15460526580548031808150 box36653_14_gram527_run0_eq (box36653_14_gram527_run8_eq)

private def box36653_14_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram527_run8 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram527_left : Option (Grid 11) := box36653_14_gram527_leftRows.map Grid.ofRows
private theorem box36653_14_gram527_left_eq : splitChild? row36653Orientation.signs box36653_14_gram527_run8 0 0 0 5 (139024183135517) false = box36653_14_gram527_left := by decide +kernel

private def box36653_14_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram527_run8 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram527_right : Option (Grid 11) := box36653_14_gram527_rightRows.map Grid.ofRows
private theorem box36653_14_gram527_right_eq : splitChild? row36653Orientation.signs box36653_14_gram527_run8 0 0 0 5 (139024183135517) true = box36653_14_gram527_right := by decide +kernel

private def box36653_14_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram527_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a685a054a083a32154803180815021506520))).map Grid.toRows)
private def box36653_14_gram528_run0 : Option (Grid 11) := box36653_14_gram528_run0Rows.map Grid.ofRows
private theorem box36653_14_gram528_run0_eq : (box36653_14_gram527_left.bind (run row36653Orientation.signs 8 0x53213250315053a8a360a685a054a083a32154803180815021506520)) = box36653_14_gram528_run0 := by decide +kernel

private def box36653_14_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram528_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a360a685))).map Grid.toRows)
private def box36653_14_gram528_run8 : Option (Grid 11) := box36653_14_gram528_run8Rows.map Grid.ofRows
private theorem box36653_14_gram528_run8_eq : (box36653_14_gram528_run0.bind (run row36653Orientation.signs 6 0x53213250315053a8a360a685)) = box36653_14_gram528_run8 := by decide +kernel

private theorem box36653_14_gram528_run : box36653_14_gram527_left.bind (run row36653Orientation.signs 14 0x53213250315053a8a360a685a054a083a32154803180815021506520) = box36653_14_gram528_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53213250315053a8a360a685a054a083a32154803180815021506520 box36653_14_gram528_run0_eq (box36653_14_gram528_run8_eq)

def box36653_14_gram528 : Tree 11 := .close 14 0x53213250315053a8a360a685a054a083a32154803180815021506520
private theorem box36653_14_gram528_checked : box36653_14_gram528.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram527_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram528_run (by decide +kernel)

private def box36653_14_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram527_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a360a6854085a054a08360524051a32121506520))).map Grid.toRows)
private def box36653_14_gram529_run0 : Option (Grid 11) := box36653_14_gram529_run0Rows.map Grid.ofRows
private theorem box36653_14_gram529_run0_eq : (box36653_14_gram527_right.bind (run row36653Orientation.signs 8 0xa450541040a5a0835480a360a6854085a054a08360524051a32121506520)) = box36653_14_gram529_run0 := by decide +kernel

private def box36653_14_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram529_run0.bind (run row36653Orientation.signs 7 0xa450541040a5a0835480a360a685))).map Grid.toRows)
private def box36653_14_gram529_run8 : Option (Grid 11) := box36653_14_gram529_run8Rows.map Grid.ofRows
private theorem box36653_14_gram529_run8_eq : (box36653_14_gram529_run0.bind (run row36653Orientation.signs 7 0xa450541040a5a0835480a360a685)) = box36653_14_gram529_run8 := by decide +kernel

private theorem box36653_14_gram529_run : box36653_14_gram527_right.bind (run row36653Orientation.signs 15 0xa450541040a5a0835480a360a6854085a054a08360524051a32121506520) = box36653_14_gram529_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa450541040a5a0835480a360a6854085a054a08360524051a32121506520 box36653_14_gram529_run0_eq (box36653_14_gram529_run8_eq)

def box36653_14_gram529 : Tree 11 := .close 15 0xa450541040a5a0835480a360a6854085a054a08360524051a32121506520
private theorem box36653_14_gram529_checked : box36653_14_gram529.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram527_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram529_run (by decide +kernel)

def box36653_14_gram527 : Tree 11 := .split 11 0xa052a285532082103210a15460526580548031808150 0 5 (139024183135517) box36653_14_gram528 box36653_14_gram529
private theorem box36653_14_gram527_checked : box36653_14_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram526_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram527_run box36653_14_gram527_left_eq box36653_14_gram527_right_eq box36653_14_gram528_checked box36653_14_gram529_checked

private theorem box36653_14_gram530_run : box36653_14_gram526_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram526_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram526_right

private def box36653_14_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram526_right 0 0 0 5 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram530_left : Option (Grid 11) := box36653_14_gram530_leftRows.map Grid.ofRows
private theorem box36653_14_gram530_left_eq : splitChild? row36653Orientation.signs box36653_14_gram526_right 0 0 0 5 (139024183135517) false = box36653_14_gram530_left := by decide +kernel

private def box36653_14_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram526_right 0 0 0 5 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram530_right : Option (Grid 11) := box36653_14_gram530_rightRows.map Grid.ofRows
private theorem box36653_14_gram530_right_eq : splitChild? row36653Orientation.signs box36653_14_gram526_right 0 0 0 5 (139024183135517) true = box36653_14_gram530_right := by decide +kernel

private def box36653_14_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram530_left.bind (run row36653Orientation.signs 8 0x53a8a321a285a052532082103210a285a1853180825081502150))).map Grid.toRows)
private def box36653_14_gram531_run0 : Option (Grid 11) := box36653_14_gram531_run0Rows.map Grid.ofRows
private theorem box36653_14_gram531_run0_eq : (box36653_14_gram530_left.bind (run row36653Orientation.signs 8 0x53a8a321a285a052532082103210a285a1853180825081502150)) = box36653_14_gram531_run0 := by decide +kernel

private def box36653_14_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram531_run0.bind (run row36653Orientation.signs 5 0x53a8a321a285a0525320))).map Grid.toRows)
private def box36653_14_gram531_run8 : Option (Grid 11) := box36653_14_gram531_run8Rows.map Grid.ofRows
private theorem box36653_14_gram531_run8_eq : (box36653_14_gram531_run0.bind (run row36653Orientation.signs 5 0x53a8a321a285a0525320)) = box36653_14_gram531_run8 := by decide +kernel

private theorem box36653_14_gram531_run : box36653_14_gram530_left.bind (run row36653Orientation.signs 13 0x53a8a321a285a052532082103210a285a1853180825081502150) = box36653_14_gram531_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a321a285a052532082103210a285a1853180825081502150 box36653_14_gram531_run0_eq (box36653_14_gram531_run8_eq)

private def box36653_14_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram531_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram531_left : Option (Grid 11) := box36653_14_gram531_leftRows.map Grid.ofRows
private theorem box36653_14_gram531_left_eq : splitChild? row36653Orientation.signs box36653_14_gram531_run8 0 0 0 8 (114367572421611) false = box36653_14_gram531_left := by decide +kernel

private def box36653_14_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram531_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram531_right : Option (Grid 11) := box36653_14_gram531_rightRows.map Grid.ofRows
private theorem box36653_14_gram531_right_eq : splitChild? row36653Orientation.signs box36653_14_gram531_run8 0 0 0 8 (114367572421611) true = box36653_14_gram531_right := by decide +kernel

private def box36653_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram531_left.bind (run row36653Orientation.signs 8 0xa085a054a0835431a32154804380a120a185a0834081a32131808150))).map Grid.toRows)
private def box36653_14_gram532_run0 : Option (Grid 11) := box36653_14_gram532_run0Rows.map Grid.ofRows
private theorem box36653_14_gram532_run0_eq : (box36653_14_gram531_left.bind (run row36653Orientation.signs 8 0xa085a054a0835431a32154804380a120a185a0834081a32131808150)) = box36653_14_gram532_run0 := by decide +kernel

private def box36653_14_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram532_run0.bind (run row36653Orientation.signs 6 0xa085a054a0835431a3215480))).map Grid.toRows)
private def box36653_14_gram532_run8 : Option (Grid 11) := box36653_14_gram532_run8Rows.map Grid.ofRows
private theorem box36653_14_gram532_run8_eq : (box36653_14_gram532_run0.bind (run row36653Orientation.signs 6 0xa085a054a0835431a3215480)) = box36653_14_gram532_run8 := by decide +kernel

private theorem box36653_14_gram532_run : box36653_14_gram531_left.bind (run row36653Orientation.signs 14 0xa085a054a0835431a32154804380a120a185a0834081a32131808150) = box36653_14_gram532_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa085a054a0835431a32154804380a120a185a0834081a32131808150 box36653_14_gram532_run0_eq (box36653_14_gram532_run8_eq)

def box36653_14_gram532 : Tree 11 := .close 14 0xa085a054a0835431a32154804380a120a185a0834081a32131808150
private theorem box36653_14_gram532_checked : box36653_14_gram532.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram531_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram532_run (by decide +kernel)

private def box36653_14_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram531_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a054a0835431a3215480438031808150))).map Grid.toRows)
private def box36653_14_gram533_run0 : Option (Grid 11) := box36653_14_gram533_run0Rows.map Grid.ofRows
private theorem box36653_14_gram533_run0_eq : (box36653_14_gram531_right.bind (run row36653Orientation.signs 8 0x83a0a380a340a085a054a0835431a3215480438031808150)) = box36653_14_gram533_run0 := by decide +kernel

private def box36653_14_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram533_run0.bind (run row36653Orientation.signs 4 0x83a0a380a340a085))).map Grid.toRows)
private def box36653_14_gram533_run8 : Option (Grid 11) := box36653_14_gram533_run8Rows.map Grid.ofRows
private theorem box36653_14_gram533_run8_eq : (box36653_14_gram533_run0.bind (run row36653Orientation.signs 4 0x83a0a380a340a085)) = box36653_14_gram533_run8 := by decide +kernel

private theorem box36653_14_gram533_run : box36653_14_gram531_right.bind (run row36653Orientation.signs 12 0x83a0a380a340a085a054a0835431a3215480438031808150) = box36653_14_gram533_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x83a0a380a340a085a054a0835431a3215480438031808150 box36653_14_gram533_run0_eq (box36653_14_gram533_run8_eq)

def box36653_14_gram533 : Tree 11 := .close 12 0x83a0a380a340a085a054a0835431a3215480438031808150
private theorem box36653_14_gram533_checked : box36653_14_gram533.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram531_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram533_run (by decide +kernel)

def box36653_14_gram531 : Tree 11 := .split 13 0x53a8a321a285a052532082103210a285a1853180825081502150 0 8 (114367572421611) box36653_14_gram532 box36653_14_gram533
private theorem box36653_14_gram531_checked : box36653_14_gram531.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram530_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram531_run box36653_14_gram531_left_eq box36653_14_gram531_right_eq box36653_14_gram532_checked box36653_14_gram533_checked

private def box36653_14_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram530_right.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a285618464834380326061208210421040856052405165803180825081502150))).map Grid.toRows)
private def box36653_14_gram534_run0 : Option (Grid 11) := box36653_14_gram534_run0Rows.map Grid.ofRows
private theorem box36653_14_gram534_run0_eq : (box36653_14_gram530_right.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a285618464834380326061208210421040856052405165803180825081502150)) = box36653_14_gram534_run0 := by decide +kernel

private def box36653_14_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram534_run0.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a2856184648343803260612082104210))).map Grid.toRows)
private def box36653_14_gram534_run8 : Option (Grid 11) := box36653_14_gram534_run8Rows.map Grid.ofRows
private theorem box36653_14_gram534_run8_eq : (box36653_14_gram534_run0.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a2856184648343803260612082104210)) = box36653_14_gram534_run8 := by decide +kernel

private def box36653_14_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram534_run8.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286))).map Grid.toRows)
private def box36653_14_gram534_run16 : Option (Grid 11) := box36653_14_gram534_run16Rows.map Grid.ofRows
private theorem box36653_14_gram534_run16_eq : (box36653_14_gram534_run8.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286)) = box36653_14_gram534_run16 := by decide +kernel

private def box36653_14_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram534_run16.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a84286))).map Grid.toRows)
private def box36653_14_gram534_run24 : Option (Grid 11) := box36653_14_gram534_run24Rows.map Grid.ofRows
private theorem box36653_14_gram534_run24_eq : (box36653_14_gram534_run16.bind (run row36653Orientation.signs 8 0x4086605265306520651053a8618440a26052a3426531643142a053a84286)) = box36653_14_gram534_run24 := by decide +kernel

private def box36653_14_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram534_run24.bind (run row36653Orientation.signs 7 0x4086605265306520651053a86184))).map Grid.toRows)
private def box36653_14_gram534_run32 : Option (Grid 11) := box36653_14_gram534_run32Rows.map Grid.ofRows
private theorem box36653_14_gram534_run32_eq : (box36653_14_gram534_run24.bind (run row36653Orientation.signs 7 0x4086605265306520651053a86184)) = box36653_14_gram534_run32 := by decide +kernel

private theorem box36653_14_gram534_run : box36653_14_gram530_right.bind (run row36653Orientation.signs 39 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a285618464834380326061208210421040856052405165803180825081502150) = box36653_14_gram534_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a285618464834380326061208210421040856052405165803180825081502150 box36653_14_gram534_run0_eq (run_from_eq row36653Orientation.signs 8 23 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a2856184648343803260612082104210 box36653_14_gram534_run8_eq (run_from_eq row36653Orientation.signs 8 15 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286 box36653_14_gram534_run16_eq (run_from_eq row36653Orientation.signs 8 7 0x4086605265306520651053a8618440a26052a3426531643142a053a84286 box36653_14_gram534_run24_eq (box36653_14_gram534_run32_eq))))

def box36653_14_gram534 : Tree 11 := .close 39 0x4086605265306520651053a8618440a26052a3426531643142a053a842866184a083a052a3426431532031204286a285618464834380326061208210421040856052405165803180825081502150
private theorem box36653_14_gram534_checked : box36653_14_gram534.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram530_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram534_run (by decide +kernel)

def box36653_14_gram530 : Tree 11 := .split 0 0x0 0 5 (139024183135517) box36653_14_gram531 box36653_14_gram534
private theorem box36653_14_gram530_checked : box36653_14_gram530.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram526_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram530_run box36653_14_gram530_left_eq box36653_14_gram530_right_eq box36653_14_gram531_checked box36653_14_gram534_checked

def box36653_14_gram526 : Tree 11 := .split 0 0x0 5 8 (-126695877778564) box36653_14_gram527 box36653_14_gram530
private theorem box36653_14_gram526_checked : box36653_14_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram525_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram526_run box36653_14_gram526_left_eq box36653_14_gram526_right_eq box36653_14_gram527_checked box36653_14_gram530_checked

private def box36653_14_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram525_right.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150))).map Grid.toRows)
private def box36653_14_gram535_run0 : Option (Grid 11) := box36653_14_gram535_run0Rows.map Grid.ofRows
private theorem box36653_14_gram535_run0_eq : (box36653_14_gram525_right.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150)) = box36653_14_gram535_run0 := by decide +kernel

private def box36653_14_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram535_run0.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a38443805360))).map Grid.toRows)
private def box36653_14_gram535_run8 : Option (Grid 11) := box36653_14_gram535_run8Rows.map Grid.ofRows
private theorem box36653_14_gram535_run8_eq : (box36653_14_gram535_run0.bind (run row36653Orientation.signs 8 0xa083a643a05253a8a285a38443805360)) = box36653_14_gram535_run8 := by decide +kernel

private theorem box36653_14_gram535_run : box36653_14_gram525_right.bind (run row36653Orientation.signs 16 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150) = box36653_14_gram535_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150 box36653_14_gram535_run0_eq (box36653_14_gram535_run8_eq)

private def box36653_14_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram535_run8 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram535_left : Option (Grid 11) := box36653_14_gram535_leftRows.map Grid.ofRows
private theorem box36653_14_gram535_left_eq : splitChild? row36653Orientation.signs box36653_14_gram535_run8 0 0 5 8 (-126695877778564) false = box36653_14_gram535_left := by decide +kernel

private def box36653_14_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram535_run8 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram535_right : Option (Grid 11) := box36653_14_gram535_rightRows.map Grid.ofRows
private theorem box36653_14_gram535_right_eq : splitChild? row36653Orientation.signs box36653_14_gram535_run8 0 0 5 8 (-126695877778564) true = box36653_14_gram535_right := by decide +kernel

private def box36653_14_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram535_left.bind (run row36653Orientation.signs 8 0xa650a64065204086a08364536052a3606530652053a8a6854085a354a054605265805480))).map Grid.toRows)
private def box36653_14_gram536_run0 : Option (Grid 11) := box36653_14_gram536_run0Rows.map Grid.ofRows
private theorem box36653_14_gram536_run0_eq : (box36653_14_gram535_left.bind (run row36653Orientation.signs 8 0xa650a64065204086a08364536052a3606530652053a8a6854085a354a054605265805480)) = box36653_14_gram536_run0 := by decide +kernel

private def box36653_14_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram536_run0.bind (run row36653Orientation.signs 8 0xa650a64065204086a08364536052a36065306520))).map Grid.toRows)
private def box36653_14_gram536_run8 : Option (Grid 11) := box36653_14_gram536_run8Rows.map Grid.ofRows
private theorem box36653_14_gram536_run8_eq : (box36653_14_gram536_run0.bind (run row36653Orientation.signs 8 0xa650a64065204086a08364536052a36065306520)) = box36653_14_gram536_run8 := by decide +kernel

private def box36653_14_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram536_run8.bind (run row36653Orientation.signs 2 0xa650a640))).map Grid.toRows)
private def box36653_14_gram536_run16 : Option (Grid 11) := box36653_14_gram536_run16Rows.map Grid.ofRows
private theorem box36653_14_gram536_run16_eq : (box36653_14_gram536_run8.bind (run row36653Orientation.signs 2 0xa650a640)) = box36653_14_gram536_run16 := by decide +kernel

private theorem box36653_14_gram536_run : box36653_14_gram535_left.bind (run row36653Orientation.signs 18 0xa650a64065204086a08364536052a3606530652053a8a6854085a354a054605265805480) = box36653_14_gram536_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa650a64065204086a08364536052a3606530652053a8a6854085a354a054605265805480 box36653_14_gram536_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa650a64065204086a08364536052a36065306520 box36653_14_gram536_run8_eq (box36653_14_gram536_run16_eq))

def box36653_14_gram536 : Tree 11 := .close 18 0xa650a64065204086a08364536052a3606530652053a8a6854085a354a054605265805480
private theorem box36653_14_gram536_checked : box36653_14_gram536.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram535_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram536_run (by decide +kernel)

private def box36653_14_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram535_right.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053a8a354543153a8a360a685))).map Grid.toRows)
private def box36653_14_gram537_run0 : Option (Grid 11) := box36653_14_gram537_run0Rows.map Grid.ofRows
private theorem box36653_14_gram537_run0_eq : (box36653_14_gram535_right.bind (run row36653Orientation.signs 8 0x50323250532053a8a35432515431315053a8a354543153a8a360a685)) = box36653_14_gram537_run0 := by decide +kernel

private def box36653_14_gram537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram537_run0.bind (run row36653Orientation.signs 6 0x50323250532053a8a3543251))).map Grid.toRows)
private def box36653_14_gram537_run8 : Option (Grid 11) := box36653_14_gram537_run8Rows.map Grid.ofRows
private theorem box36653_14_gram537_run8_eq : (box36653_14_gram537_run0.bind (run row36653Orientation.signs 6 0x50323250532053a8a3543251)) = box36653_14_gram537_run8 := by decide +kernel

private theorem box36653_14_gram537_run : box36653_14_gram535_right.bind (run row36653Orientation.signs 14 0x50323250532053a8a35432515431315053a8a354543153a8a360a685) = box36653_14_gram537_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50323250532053a8a35432515431315053a8a354543153a8a360a685 box36653_14_gram537_run0_eq (box36653_14_gram537_run8_eq)

def box36653_14_gram537 : Tree 11 := .close 14 0x50323250532053a8a35432515431315053a8a354543153a8a360a685
private theorem box36653_14_gram537_checked : box36653_14_gram537.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram535_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram537_run (by decide +kernel)

def box36653_14_gram535 : Tree 11 := .split 16 0xa083a643a05253a8a285a3844380536065205310821040856052658031808150 5 8 (-126695877778564) box36653_14_gram536 box36653_14_gram537
private theorem box36653_14_gram535_checked : box36653_14_gram535.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram525_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram535_run box36653_14_gram535_left_eq box36653_14_gram535_right_eq box36653_14_gram536_checked box36653_14_gram537_checked

def box36653_14_gram525 : Tree 11 := .split 2 0x40512150 0 8 (126695877778564) box36653_14_gram526 box36653_14_gram535
private theorem box36653_14_gram525_checked : box36653_14_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram509_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram525_run box36653_14_gram525_left_eq box36653_14_gram525_right_eq box36653_14_gram526_checked box36653_14_gram535_checked

def box36653_14_gram509 : Tree 11 := .split 0 0x0 0 5 (126695877778564) box36653_14_gram510 box36653_14_gram525
private theorem box36653_14_gram509_checked : box36653_14_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram501_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram509_run box36653_14_gram509_left_eq box36653_14_gram509_right_eq box36653_14_gram510_checked box36653_14_gram525_checked

def box36653_14_gram501 : Tree 11 := .split 1 0xa083 5 8 (-151352488492470) box36653_14_gram502 box36653_14_gram509
private theorem box36653_14_gram501_checked : box36653_14_gram501.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram500_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram501_run box36653_14_gram501_left_eq box36653_14_gram501_right_eq box36653_14_gram502_checked box36653_14_gram509_checked

private def box36653_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram500_right.bind (run row36653Orientation.signs 5 0x53204085605265808130))).map Grid.toRows)
private def box36653_14_gram538_run0 : Option (Grid 11) := box36653_14_gram538_run0Rows.map Grid.ofRows
private theorem box36653_14_gram538_run0_eq : (box36653_14_gram500_right.bind (run row36653Orientation.signs 5 0x53204085605265808130)) = box36653_14_gram538_run0 := by decide +kernel

private theorem box36653_14_gram538_run : box36653_14_gram500_right.bind (run row36653Orientation.signs 5 0x53204085605265808130) = box36653_14_gram538_run0 :=
  box36653_14_gram538_run0_eq

private def box36653_14_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram538_run0 0 0 5 8 (-151352488492470) false).map Grid.toRows)
private def box36653_14_gram538_left : Option (Grid 11) := box36653_14_gram538_leftRows.map Grid.ofRows
private theorem box36653_14_gram538_left_eq : splitChild? row36653Orientation.signs box36653_14_gram538_run0 0 0 5 8 (-151352488492470) false = box36653_14_gram538_left := by decide +kernel

private def box36653_14_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram538_run0 0 0 5 8 (-151352488492470) true).map Grid.toRows)
private def box36653_14_gram538_right : Option (Grid 11) := box36653_14_gram538_rightRows.map Grid.ofRows
private theorem box36653_14_gram538_right_eq : splitChild? row36653Orientation.signs box36653_14_gram538_run0 0 0 5 8 (-151352488492470) true = box36653_14_gram538_right := by decide +kernel

private def box36653_14_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram538_left.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052438085605360326021506520541082104210a08682a540855062605265808150))).map Grid.toRows)
private def box36653_14_gram539_run0 : Option (Grid 11) := box36653_14_gram539_run0Rows.map Grid.ofRows
private theorem box36653_14_gram539_run0_eq : (box36653_14_gram538_left.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052438085605360326021506520541082104210a08682a540855062605265808150)) = box36653_14_gram539_run0 := by decide +kernel

private def box36653_14_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram539_run0.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a6435062605243808560536032602150652054108210))).map Grid.toRows)
private def box36653_14_gram539_run8 : Option (Grid 11) := box36653_14_gram539_run8Rows.map Grid.ofRows
private theorem box36653_14_gram539_run8_eq : (box36653_14_gram539_run0.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a6435062605243808560536032602150652054108210)) = box36653_14_gram539_run8 := by decide +kernel

private def box36653_14_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram539_run8.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052))).map Grid.toRows)
private def box36653_14_gram539_run16 : Option (Grid 11) := box36653_14_gram539_run16Rows.map Grid.ofRows
private theorem box36653_14_gram539_run16_eq : (box36653_14_gram539_run8.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052)) = box36653_14_gram539_run16 := by decide +kernel

private def box36653_14_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram539_run16.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685))).map Grid.toRows)
private def box36653_14_gram539_run24 : Option (Grid 11) := box36653_14_gram539_run24Rows.map Grid.ofRows
private theorem box36653_14_gram539_run24_eq : (box36653_14_gram539_run16.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685)) = box36653_14_gram539_run24 := by decide +kernel

private def box36653_14_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram539_run24.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350))).map Grid.toRows)
private def box36653_14_gram539_run32 : Option (Grid 11) := box36653_14_gram539_run32Rows.map Grid.ofRows
private theorem box36653_14_gram539_run32_eq : (box36653_14_gram539_run24.bind (run row36653Orientation.signs 8 0x108550a454a3a063a653a453a4824350)) = box36653_14_gram539_run32 := by decide +kernel

private theorem box36653_14_gram539_run : box36653_14_gram538_left.bind (run row36653Orientation.signs 40 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052438085605360326021506520541082104210a08682a540855062605265808150) = box36653_14_gram539_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052438085605360326021506520541082104210a08682a540855062605265808150 box36653_14_gram539_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a6435062605243808560536032602150652054108210 box36653_14_gram539_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052 box36653_14_gram539_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685 box36653_14_gram539_run24_eq (box36653_14_gram539_run32_eq))))

def box36653_14_gram539 : Tree 11 := .close 40 0x108550a454a3a063a653a453a4824350a6306520532054108210421032a8a685438553a4a354a254a054a64350626052438085605360326021506520541082104210a08682a540855062605265808150
private theorem box36653_14_gram539_checked : box36653_14_gram539.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram538_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram539_run (by decide +kernel)

private theorem box36653_14_gram540_run : box36653_14_gram538_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram538_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram538_right

private def box36653_14_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram538_right 0 0 0 5 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram540_left : Option (Grid 11) := box36653_14_gram540_leftRows.map Grid.ofRows
private theorem box36653_14_gram540_left_eq : splitChild? row36653Orientation.signs box36653_14_gram538_right 0 0 0 5 (126695877778564) false = box36653_14_gram540_left := by decide +kernel

private def box36653_14_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram538_right 0 0 0 5 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram540_right : Option (Grid 11) := box36653_14_gram540_rightRows.map Grid.ofRows
private theorem box36653_14_gram540_right_eq : splitChild? row36653Orientation.signs box36653_14_gram538_right 0 0 0 5 (126695877778564) true = box36653_14_gram540_right := by decide +kernel

private def box36653_14_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram540_left.bind (run row36653Orientation.signs 8 0x536032604286a28582108152821081528210421021505320))).map Grid.toRows)
private def box36653_14_gram541_run0 : Option (Grid 11) := box36653_14_gram541_run0Rows.map Grid.ofRows
private theorem box36653_14_gram541_run0_eq : (box36653_14_gram540_left.bind (run row36653Orientation.signs 8 0x536032604286a28582108152821081528210421021505320)) = box36653_14_gram541_run0 := by decide +kernel

private def box36653_14_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram541_run0.bind (run row36653Orientation.signs 4 0x536032604286a285))).map Grid.toRows)
private def box36653_14_gram541_run8 : Option (Grid 11) := box36653_14_gram541_run8Rows.map Grid.ofRows
private theorem box36653_14_gram541_run8_eq : (box36653_14_gram541_run0.bind (run row36653Orientation.signs 4 0x536032604286a285)) = box36653_14_gram541_run8 := by decide +kernel

private theorem box36653_14_gram541_run : box36653_14_gram540_left.bind (run row36653Orientation.signs 12 0x536032604286a28582108152821081528210421021505320) = box36653_14_gram541_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x536032604286a28582108152821081528210421021505320 box36653_14_gram541_run0_eq (box36653_14_gram541_run8_eq)

private def box36653_14_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram541_run8 0 0 0 8 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram541_left : Option (Grid 11) := box36653_14_gram541_leftRows.map Grid.ofRows
private theorem box36653_14_gram541_left_eq : splitChild? row36653Orientation.signs box36653_14_gram541_run8 0 0 0 8 (176009099206376) false = box36653_14_gram541_left := by decide +kernel

private def box36653_14_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram541_run8 0 0 0 8 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram541_right : Option (Grid 11) := box36653_14_gram541_rightRows.map Grid.ofRows
private theorem box36653_14_gram541_right_eq : splitChild? row36653Orientation.signs box36653_14_gram541_run8 0 0 0 8 (176009099206376) true = box36653_14_gram541_right := by decide +kernel

private def box36653_14_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram541_left.bind (run row36653Orientation.signs 3 0x53a8a3424380))).map Grid.toRows)
private def box36653_14_gram542_run0 : Option (Grid 11) := box36653_14_gram542_run0Rows.map Grid.ofRows
private theorem box36653_14_gram542_run0_eq : (box36653_14_gram541_left.bind (run row36653Orientation.signs 3 0x53a8a3424380)) = box36653_14_gram542_run0 := by decide +kernel

private theorem box36653_14_gram542_run : box36653_14_gram541_left.bind (run row36653Orientation.signs 3 0x53a8a3424380) = box36653_14_gram542_run0 :=
  box36653_14_gram542_run0_eq

private def box36653_14_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram542_run0 0 0 5 8 (-126695877778564) false).map Grid.toRows)
private def box36653_14_gram542_left : Option (Grid 11) := box36653_14_gram542_leftRows.map Grid.ofRows
private theorem box36653_14_gram542_left_eq : splitChild? row36653Orientation.signs box36653_14_gram542_run0 0 0 5 8 (-126695877778564) false = box36653_14_gram542_left := by decide +kernel

private def box36653_14_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram542_run0 0 0 5 8 (-126695877778564) true).map Grid.toRows)
private def box36653_14_gram542_right : Option (Grid 11) := box36653_14_gram542_rightRows.map Grid.ofRows
private theorem box36653_14_gram542_right_eq : splitChild? row36653Orientation.signs box36653_14_gram542_run0 0 0 5 8 (-126695877778564) true = box36653_14_gram542_right := by decide +kernel

private def box36653_14_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram542_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150))).map Grid.toRows)
private def box36653_14_gram543_run0 : Option (Grid 11) := box36653_14_gram543_run0Rows.map Grid.ofRows
private theorem box36653_14_gram543_run0_eq : (box36653_14_gram542_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150)) = box36653_14_gram543_run0 := by decide +kernel

private theorem box36653_14_gram543_run : box36653_14_gram542_left.bind (run row36653Orientation.signs 8 0x532053a832a8a285a354543131808150) = box36653_14_gram543_run0 :=
  box36653_14_gram543_run0_eq

def box36653_14_gram543 : Tree 11 := .close 8 0x532053a832a8a285a354543131808150
private theorem box36653_14_gram543_checked : box36653_14_gram543.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram542_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram543_run (by decide +kernel)

private def box36653_14_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram542_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285))).map Grid.toRows)
private def box36653_14_gram544_run0 : Option (Grid 11) := box36653_14_gram544_run0Rows.map Grid.ofRows
private theorem box36653_14_gram544_run0_eq : (box36653_14_gram542_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431312053a8a2853285)) = box36653_14_gram544_run0 := by decide +kernel

private def box36653_14_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram544_run0.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_14_gram544_run8 : Option (Grid 11) := box36653_14_gram544_run8Rows.map Grid.ofRows
private theorem box36653_14_gram544_run8_eq : (box36653_14_gram544_run0.bind (run row36653Orientation.signs 1 0x5320)) = box36653_14_gram544_run8 := by decide +kernel

private theorem box36653_14_gram544_run : box36653_14_gram542_right.bind (run row36653Orientation.signs 9 0x532053a832a8a3545431312053a8a2853285) = box36653_14_gram544_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x532053a832a8a3545431312053a8a2853285 box36653_14_gram544_run0_eq (box36653_14_gram544_run8_eq)

def box36653_14_gram544 : Tree 11 := .close 9 0x532053a832a8a3545431312053a8a2853285
private theorem box36653_14_gram544_checked : box36653_14_gram544.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram542_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram544_run (by decide +kernel)

def box36653_14_gram542 : Tree 11 := .split 3 0x53a8a3424380 5 8 (-126695877778564) box36653_14_gram543 box36653_14_gram544
private theorem box36653_14_gram542_checked : box36653_14_gram542.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram541_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram542_run box36653_14_gram542_left_eq box36653_14_gram542_right_eq box36653_14_gram543_checked box36653_14_gram544_checked

private def box36653_14_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram541_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a34243804210428640858210))).map Grid.toRows)
private def box36653_14_gram545_run0 : Option (Grid 11) := box36653_14_gram545_run0Rows.map Grid.ofRows
private theorem box36653_14_gram545_run0_eq : (box36653_14_gram541_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a34243804210428640858210)) = box36653_14_gram545_run0 := by decide +kernel

private def box36653_14_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram545_run0.bind (run row36653Orientation.signs 2 0x50323250))).map Grid.toRows)
private def box36653_14_gram545_run8 : Option (Grid 11) := box36653_14_gram545_run8Rows.map Grid.ofRows
private theorem box36653_14_gram545_run8_eq : (box36653_14_gram545_run0.bind (run row36653Orientation.signs 2 0x50323250)) = box36653_14_gram545_run8 := by decide +kernel

private theorem box36653_14_gram545_run : box36653_14_gram541_right.bind (run row36653Orientation.signs 10 0x5032325053a832a8a34243804210428640858210) = box36653_14_gram545_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5032325053a832a8a34243804210428640858210 box36653_14_gram545_run0_eq (box36653_14_gram545_run8_eq)

def box36653_14_gram545 : Tree 11 := .close 10 0x5032325053a832a8a34243804210428640858210
private theorem box36653_14_gram545_checked : box36653_14_gram545.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram541_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram545_run (by decide +kernel)

def box36653_14_gram541 : Tree 11 := .split 12 0x536032604286a28582108152821081528210421021505320 0 8 (176009099206376) box36653_14_gram542 box36653_14_gram545
private theorem box36653_14_gram541_checked : box36653_14_gram541.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram540_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram541_run box36653_14_gram541_left_eq box36653_14_gram541_right_eq box36653_14_gram542_checked box36653_14_gram545_checked

private def box36653_14_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram540_right.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a6438152643143808260326081603160615064306520612054104085805260524051658021506520))).map Grid.toRows)
private def box36653_14_gram546_run0 : Option (Grid 11) := box36653_14_gram546_run0Rows.map Grid.ofRows
private theorem box36653_14_gram546_run0_eq : (box36653_14_gram540_right.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a6438152643143808260326081603160615064306520612054104085805260524051658021506520)) = box36653_14_gram546_run0 := by decide +kernel

private def box36653_14_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run0.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a64381526431438082603260816031606150643065206120))).map Grid.toRows)
private def box36653_14_gram546_run8 : Option (Grid 11) := box36653_14_gram546_run8Rows.map Grid.ofRows
private theorem box36653_14_gram546_run8_eq : (box36653_14_gram546_run0.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a64381526431438082603260816031606150643065206120)) = box36653_14_gram546_run8 := by decide +kernel

private def box36653_14_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run8.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a643815264314380))).map Grid.toRows)
private def box36653_14_gram546_run16 : Option (Grid 11) := box36653_14_gram546_run16Rows.map Grid.ofRows
private theorem box36653_14_gram546_run16_eq : (box36653_14_gram546_run8.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a643815264314380)) = box36653_14_gram546_run16 := by decide +kernel

private def box36653_14_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run16.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a3215360316031206510))).map Grid.toRows)
private def box36653_14_gram546_run24 : Option (Grid 11) := box36653_14_gram546_run24Rows.map Grid.ofRows
private theorem box36653_14_gram546_run24_eq : (box36653_14_gram546_run16.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a3215360316031206510)) = box36653_14_gram546_run24 := by decide +kernel

private def box36653_14_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run24.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184))).map Grid.toRows)
private def box36653_14_gram546_run32 : Option (Grid 11) := box36653_14_gram546_run32Rows.map Grid.ofRows
private theorem box36653_14_gram546_run32_eq : (box36653_14_gram546_run24.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184)) = box36653_14_gram546_run32 := by decide +kernel

private def box36653_14_gram546_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run32.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160))).map Grid.toRows)
private def box36653_14_gram546_run40 : Option (Grid 11) := box36653_14_gram546_run40Rows.map Grid.ofRows
private theorem box36653_14_gram546_run40_eq : (box36653_14_gram546_run32.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160)) = box36653_14_gram546_run40 := by decide +kernel

private def box36653_14_gram546_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run40.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354))).map Grid.toRows)
private def box36653_14_gram546_run48 : Option (Grid 11) := box36653_14_gram546_run48Rows.map Grid.ofRows
private theorem box36653_14_gram546_run48_eq : (box36653_14_gram546_run40.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354)) = box36653_14_gram546_run48 := by decide +kernel

private def box36653_14_gram546_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run48.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a6803260))).map Grid.toRows)
private def box36653_14_gram546_run56 : Option (Grid 11) := box36653_14_gram546_run56Rows.map Grid.ofRows
private theorem box36653_14_gram546_run56_eq : (box36653_14_gram546_run48.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a6803260)) = box36653_14_gram546_run56 := by decide +kernel

private def box36653_14_gram546_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run56.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063))).map Grid.toRows)
private def box36653_14_gram546_run64 : Option (Grid 11) := box36653_14_gram546_run64Rows.map Grid.ofRows
private theorem box36653_14_gram546_run64_eq : (box36653_14_gram546_run56.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063)) = box36653_14_gram546_run64 := by decide +kernel

private def box36653_14_gram546_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run64.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510))).map Grid.toRows)
private def box36653_14_gram546_run72 : Option (Grid 11) := box36653_14_gram546_run72Rows.map Grid.ofRows
private theorem box36653_14_gram546_run72_eq : (box36653_14_gram546_run64.bind (run row36653Orientation.signs 8 0x318663a531a5a68561848164a160a6406520532031206510)) = box36653_14_gram546_run72 := by decide +kernel

private def box36653_14_gram546_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram546_run72.bind (run row36653Orientation.signs 4 0x318663a531a5a685))).map Grid.toRows)
private def box36653_14_gram546_run80 : Option (Grid 11) := box36653_14_gram546_run80Rows.map Grid.ofRows
private theorem box36653_14_gram546_run80_eq : (box36653_14_gram546_run72.bind (run row36653Orientation.signs 4 0x318663a531a5a685)) = box36653_14_gram546_run80 := by decide +kernel

private theorem box36653_14_gram546_run : box36653_14_gram540_right.bind (run row36653Orientation.signs 84 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a6438152643143808260326081603160615064306520612054104085805260524051658021506520) = box36653_14_gram546_run80 :=
  run_from_eq row36653Orientation.signs 8 76 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a6438152643143808260326081603160615064306520612054104085805260524051658021506520 box36653_14_gram546_run0_eq (run_from_eq row36653Orientation.signs 8 68 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a64381526431438082603260816031606150643065206120 box36653_14_gram546_run8_eq (run_from_eq row36653Orientation.signs 8 60 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a643815264314380 box36653_14_gram546_run16_eq (run_from_eq row36653Orientation.signs 8 52 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a3215360316031206510 box36653_14_gram546_run24_eq (run_from_eq row36653Orientation.signs 8 44 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184 box36653_14_gram546_run32_eq (run_from_eq row36653Orientation.signs 8 36 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160 box36653_14_gram546_run40_eq (run_from_eq row36653Orientation.signs 8 28 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354 box36653_14_gram546_run48_eq (run_from_eq row36653Orientation.signs 8 20 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a6803260 box36653_14_gram546_run56_eq (run_from_eq row36653Orientation.signs 8 12 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063 box36653_14_gram546_run64_eq (run_from_eq row36653Orientation.signs 8 4 0x318663a531a5a68561848164a160a6406520532031206510 box36653_14_gram546_run72_eq (box36653_14_gram546_run80_eq))))))))))

def box36653_14_gram546 : Tree 11 := .close 84 0x318663a531a5a68561848164a160a6406520532031206510641040a6a68561848164a154a054a063815361532153605265315431a680326081603160652053206410a6856184a354a0638153615360526531543181603160325065205320612053a832a8a6856184a354a0836052a32153603160312065106410a2856184a154a6438152643143808260326081603160615064306520612054104085805260524051658021506520
private theorem box36653_14_gram546_checked : box36653_14_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram540_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram546_run (by decide +kernel)

def box36653_14_gram540 : Tree 11 := .split 0 0x0 0 5 (126695877778564) box36653_14_gram541 box36653_14_gram546
private theorem box36653_14_gram540_checked : box36653_14_gram540.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram538_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram540_run box36653_14_gram540_left_eq box36653_14_gram540_right_eq box36653_14_gram541_checked box36653_14_gram546_checked

def box36653_14_gram538 : Tree 11 := .split 5 0x53204085605265808130 5 8 (-151352488492470) box36653_14_gram539 box36653_14_gram540
private theorem box36653_14_gram538_checked : box36653_14_gram538.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram500_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram538_run box36653_14_gram538_left_eq box36653_14_gram538_right_eq box36653_14_gram539_checked box36653_14_gram540_checked

def box36653_14_gram500 : Tree 11 := .split 1 0x2150 0 8 (151352488492470) box36653_14_gram501 box36653_14_gram538
theorem box36653_14_gram500_checked : box36653_14_gram500.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram499_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram500_run box36653_14_gram500_left_eq box36653_14_gram500_right_eq box36653_14_gram501_checked box36653_14_gram538_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

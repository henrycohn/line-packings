module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_3_gram406_run : box36647_3_gram282_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram282_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram282_right

private def box36647_3_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_right 0 0 5 6 (93026894887998) false).map Grid.toRows)
private def box36647_3_gram406_left : Option (Grid 11) := box36647_3_gram406_leftRows.map Grid.ofRows
private theorem box36647_3_gram406_left_eq : splitChild? row36647Orientation.signs box36647_3_gram282_right 0 0 5 6 (93026894887998) false = box36647_3_gram406_left := by decide +kernel

private def box36647_3_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_right 0 0 5 6 (93026894887998) true).map Grid.toRows)
private def box36647_3_gram406_right : Option (Grid 11) := box36647_3_gram406_rightRows.map Grid.ofRows
private theorem box36647_3_gram406_right_eq : splitChild? row36647Orientation.signs box36647_3_gram282_right 0 0 5 6 (93026894887998) true = box36647_3_gram406_right := by decide +kernel

private def box36647_3_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram406_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_3_gram407_run0 : Option (Grid 11) := box36647_3_gram407_run0Rows.map Grid.ofRows
private theorem box36647_3_gram407_run0_eq : (box36647_3_gram406_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_3_gram407_run0 := by decide +kernel

private theorem box36647_3_gram407_run : box36647_3_gram406_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_3_gram407_run0 :=
  box36647_3_gram407_run0_eq

private def box36647_3_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram407_run0 0 0 4 5 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram407_left : Option (Grid 11) := box36647_3_gram407_leftRows.map Grid.ofRows
private theorem box36647_3_gram407_left_eq : splitChild? row36647Orientation.signs box36647_3_gram407_run0 0 0 4 5 (144482044541165) false = box36647_3_gram407_left := by decide +kernel

private def box36647_3_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram407_run0 0 0 4 5 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram407_right : Option (Grid 11) := box36647_3_gram407_rightRows.map Grid.ofRows
private theorem box36647_3_gram407_right_eq : splitChild? row36647Orientation.signs box36647_3_gram407_run0 0 0 4 5 (144482044541165) true = box36647_3_gram407_right := by decide +kernel

private def box36647_3_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram407_left.bind (run row36647Orientation.signs 4 0x425121a661949154))).map Grid.toRows)
private def box36647_3_gram408_run0 : Option (Grid 11) := box36647_3_gram408_run0Rows.map Grid.ofRows
private theorem box36647_3_gram408_run0_eq : (box36647_3_gram407_left.bind (run row36647Orientation.signs 4 0x425121a661949154)) = box36647_3_gram408_run0 := by decide +kernel

private theorem box36647_3_gram408_run : box36647_3_gram407_left.bind (run row36647Orientation.signs 4 0x425121a661949154) = box36647_3_gram408_run0 :=
  box36647_3_gram408_run0_eq

private def box36647_3_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram408_run0 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram408_left : Option (Grid 11) := box36647_3_gram408_leftRows.map Grid.ofRows
private theorem box36647_3_gram408_left_eq : splitChild? row36647Orientation.signs box36647_3_gram408_run0 0 0 4 6 (-41571745234832) false = box36647_3_gram408_left := by decide +kernel

private def box36647_3_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram408_run0 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram408_right : Option (Grid 11) := box36647_3_gram408_rightRows.map Grid.ofRows
private theorem box36647_3_gram408_right_eq : splitChild? row36647Orientation.signs box36647_3_gram408_run0 0 0 4 6 (-41571745234832) true = box36647_3_gram408_right := by decide +kernel

private def box36647_3_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram408_left.bind (run row36647Orientation.signs 3 0xa054a46242a6))).map Grid.toRows)
private def box36647_3_gram409_run0 : Option (Grid 11) := box36647_3_gram409_run0Rows.map Grid.ofRows
private theorem box36647_3_gram409_run0_eq : (box36647_3_gram408_left.bind (run row36647Orientation.signs 3 0xa054a46242a6)) = box36647_3_gram409_run0 := by decide +kernel

private theorem box36647_3_gram409_run : box36647_3_gram408_left.bind (run row36647Orientation.signs 3 0xa054a46242a6) = box36647_3_gram409_run0 :=
  box36647_3_gram409_run0_eq

def box36647_3_gram409 : Tree 11 := .close 3 0xa054a46242a6
private theorem box36647_3_gram409_checked : box36647_3_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram408_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram409_run (by decide +kernel)

private def box36647_3_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram408_right.bind (run row36647Orientation.signs 3 0x42a6a4656541))).map Grid.toRows)
private def box36647_3_gram410_run0 : Option (Grid 11) := box36647_3_gram410_run0Rows.map Grid.ofRows
private theorem box36647_3_gram410_run0_eq : (box36647_3_gram408_right.bind (run row36647Orientation.signs 3 0x42a6a4656541)) = box36647_3_gram410_run0 := by decide +kernel

private theorem box36647_3_gram410_run : box36647_3_gram408_right.bind (run row36647Orientation.signs 3 0x42a6a4656541) = box36647_3_gram410_run0 :=
  box36647_3_gram410_run0_eq

def box36647_3_gram410 : Tree 11 := .close 3 0x42a6a4656541
private theorem box36647_3_gram410_checked : box36647_3_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram408_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram410_run (by decide +kernel)

def box36647_3_gram408 : Tree 11 := .split 4 0x425121a661949154 4 6 (-41571745234832) box36647_3_gram409 box36647_3_gram410
private theorem box36647_3_gram408_checked : box36647_3_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram407_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram408_run box36647_3_gram408_left_eq box36647_3_gram408_right_eq box36647_3_gram409_checked box36647_3_gram410_checked

private def box36647_3_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram407_right.bind (run row36647Orientation.signs 8 0x4251215050419154405195415041915440519541504142a69154a451405195415041))).map Grid.toRows)
private def box36647_3_gram411_run0 : Option (Grid 11) := box36647_3_gram411_run0Rows.map Grid.ofRows
private theorem box36647_3_gram411_run0_eq : (box36647_3_gram407_right.bind (run row36647Orientation.signs 8 0x4251215050419154405195415041915440519541504142a69154a451405195415041)) = box36647_3_gram411_run0 := by decide +kernel

private def box36647_3_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram411_run0.bind (run row36647Orientation.signs 8 0x425121505041915440519541504191544051))).map Grid.toRows)
private def box36647_3_gram411_run8 : Option (Grid 11) := box36647_3_gram411_run8Rows.map Grid.ofRows
private theorem box36647_3_gram411_run8_eq : (box36647_3_gram411_run0.bind (run row36647Orientation.signs 8 0x425121505041915440519541504191544051)) = box36647_3_gram411_run8 := by decide +kernel

private def box36647_3_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram411_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram411_run16 : Option (Grid 11) := box36647_3_gram411_run16Rows.map Grid.ofRows
private theorem box36647_3_gram411_run16_eq : (box36647_3_gram411_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram411_run16 := by decide +kernel

private theorem box36647_3_gram411_run : box36647_3_gram407_right.bind (run row36647Orientation.signs 17 0x4251215050419154405195415041915440519541504142a69154a451405195415041) = box36647_3_gram411_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x4251215050419154405195415041915440519541504142a69154a451405195415041 box36647_3_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x425121505041915440519541504191544051 box36647_3_gram411_run8_eq (box36647_3_gram411_run16_eq))

private def box36647_3_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram411_run16 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram411_left : Option (Grid 11) := box36647_3_gram411_leftRows.map Grid.ofRows
private theorem box36647_3_gram411_left_eq : splitChild? row36647Orientation.signs box36647_3_gram411_run16 0 0 4 6 (-41571745234832) false = box36647_3_gram411_left := by decide +kernel

private def box36647_3_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram411_run16 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram411_right : Option (Grid 11) := box36647_3_gram411_rightRows.map Grid.ofRows
private theorem box36647_3_gram411_right_eq : splitChild? row36647Orientation.signs box36647_3_gram411_run16 0 0 4 6 (-41571745234832) true = box36647_3_gram411_right := by decide +kernel

private def box36647_3_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram411_left.bind (run row36647Orientation.signs 8 0x5462645265425461645142516541215061a56542504242514051215050424251405121505042425142a621a66194))).map Grid.toRows)
private def box36647_3_gram412_run0 : Option (Grid 11) := box36647_3_gram412_run0Rows.map Grid.ofRows
private theorem box36647_3_gram412_run0_eq : (box36647_3_gram411_left.bind (run row36647Orientation.signs 8 0x5462645265425461645142516541215061a56542504242514051215050424251405121505042425142a621a66194)) = box36647_3_gram412_run0 := by decide +kernel

private def box36647_3_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram412_run0.bind (run row36647Orientation.signs 8 0x5462645265425461645142516541215061a5654250424251405121505042))).map Grid.toRows)
private def box36647_3_gram412_run8 : Option (Grid 11) := box36647_3_gram412_run8Rows.map Grid.ofRows
private theorem box36647_3_gram412_run8_eq : (box36647_3_gram412_run0.bind (run row36647Orientation.signs 8 0x5462645265425461645142516541215061a5654250424251405121505042)) = box36647_3_gram412_run8 := by decide +kernel

private def box36647_3_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram412_run8.bind (run row36647Orientation.signs 7 0x5462645265425461645142516541))).map Grid.toRows)
private def box36647_3_gram412_run16 : Option (Grid 11) := box36647_3_gram412_run16Rows.map Grid.ofRows
private theorem box36647_3_gram412_run16_eq : (box36647_3_gram412_run8.bind (run row36647Orientation.signs 7 0x5462645265425461645142516541)) = box36647_3_gram412_run16 := by decide +kernel

private theorem box36647_3_gram412_run : box36647_3_gram411_left.bind (run row36647Orientation.signs 23 0x5462645265425461645142516541215061a56542504242514051215050424251405121505042425142a621a66194) = box36647_3_gram412_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x5462645265425461645142516541215061a56542504242514051215050424251405121505042425142a621a66194 box36647_3_gram412_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x5462645265425461645142516541215061a5654250424251405121505042 box36647_3_gram412_run8_eq (box36647_3_gram412_run16_eq))

def box36647_3_gram412 : Tree 11 := .close 23 0x5462645265425461645142516541215061a56542504242514051215050424251405121505042425142a621a66194
private theorem box36647_3_gram412_checked : box36647_3_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram411_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram412_run (by decide +kernel)

private def box36647_3_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram411_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462))).map Grid.toRows)
private def box36647_3_gram413_run0 : Option (Grid 11) := box36647_3_gram413_run0Rows.map Grid.ofRows
private theorem box36647_3_gram413_run0_eq : (box36647_3_gram411_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462)) = box36647_3_gram413_run0 := by decide +kernel

private theorem box36647_3_gram413_run : box36647_3_gram411_right.bind (run row36647Orientation.signs 4 0xa26565a4a264a462) = box36647_3_gram413_run0 :=
  box36647_3_gram413_run0_eq

def box36647_3_gram413 : Tree 11 := .close 4 0xa26565a4a264a462
private theorem box36647_3_gram413_checked : box36647_3_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram411_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram413_run (by decide +kernel)

def box36647_3_gram411 : Tree 11 := .split 17 0x4251215050419154405195415041915440519541504142a69154a451405195415041 4 6 (-41571745234832) box36647_3_gram412 box36647_3_gram413
private theorem box36647_3_gram411_checked : box36647_3_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram407_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram411_run box36647_3_gram411_left_eq box36647_3_gram411_right_eq box36647_3_gram412_checked box36647_3_gram413_checked

def box36647_3_gram407 : Tree 11 := .split 2 0x61a5a265 4 5 (144482044541165) box36647_3_gram408 box36647_3_gram411
private theorem box36647_3_gram407_checked : box36647_3_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram406_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram407_run box36647_3_gram407_left_eq box36647_3_gram407_right_eq box36647_3_gram408_checked box36647_3_gram411_checked

private theorem box36647_3_gram414_run : box36647_3_gram406_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram406_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram406_right

private def box36647_3_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram406_right 0 0 4 5 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram414_left : Option (Grid 11) := box36647_3_gram414_leftRows.map Grid.ofRows
private theorem box36647_3_gram414_left_eq : splitChild? row36647Orientation.signs box36647_3_gram406_right 0 0 4 5 (144482044541165) false = box36647_3_gram414_left := by decide +kernel

private def box36647_3_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram406_right 0 0 4 5 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram414_right : Option (Grid 11) := box36647_3_gram414_rightRows.map Grid.ofRows
private theorem box36647_3_gram414_right_eq : splitChild? row36647Orientation.signs box36647_3_gram406_right 0 0 4 5 (144482044541165) true = box36647_3_gram414_right := by decide +kernel

private theorem box36647_3_gram415_run : box36647_3_gram414_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram414_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram414_left

private def box36647_3_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram414_left 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram415_left : Option (Grid 11) := box36647_3_gram415_leftRows.map Grid.ofRows
private theorem box36647_3_gram415_left_eq : splitChild? row36647Orientation.signs box36647_3_gram414_left 0 0 4 6 (-41571745234832) false = box36647_3_gram415_left := by decide +kernel

private def box36647_3_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram414_left 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram415_right : Option (Grid 11) := box36647_3_gram415_rightRows.map Grid.ofRows
private theorem box36647_3_gram415_right_eq : splitChild? row36647Orientation.signs box36647_3_gram414_left 0 0 4 6 (-41571745234832) true = box36647_3_gram415_right := by decide +kernel

private def box36647_3_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram415_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_3_gram416_run0 : Option (Grid 11) := box36647_3_gram416_run0Rows.map Grid.ofRows
private theorem box36647_3_gram416_run0_eq : (box36647_3_gram415_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_3_gram416_run0 := by decide +kernel

private theorem box36647_3_gram416_run : box36647_3_gram415_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_3_gram416_run0 :=
  box36647_3_gram416_run0_eq

private def box36647_3_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram416_run0 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram416_left : Option (Grid 11) := box36647_3_gram416_leftRows.map Grid.ofRows
private theorem box36647_3_gram416_left_eq : splitChild? row36647Orientation.signs box36647_3_gram416_run0 0 0 5 6 (144482044541165) false = box36647_3_gram416_left := by decide +kernel

private def box36647_3_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram416_run0 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram416_right : Option (Grid 11) := box36647_3_gram416_rightRows.map Grid.ofRows
private theorem box36647_3_gram416_right_eq : splitChild? row36647Orientation.signs box36647_3_gram416_run0 0 0 5 6 (144482044541165) true = box36647_3_gram416_right := by decide +kernel

private def box36647_3_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram416_left.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154546264526542425142a621a6619464526152425142a621a5a265))).map Grid.toRows)
private def box36647_3_gram417_run0 : Option (Grid 11) := box36647_3_gram417_run0Rows.map Grid.ofRows
private theorem box36647_3_gram417_run0_eq : (box36647_3_gram416_left.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154546264526542425142a621a6619464526152425142a621a5a265)) = box36647_3_gram417_run0 := by decide +kernel

private def box36647_3_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram417_run0.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154546264526542425142a6))).map Grid.toRows)
private def box36647_3_gram417_run8 : Option (Grid 11) := box36647_3_gram417_run8Rows.map Grid.ofRows
private theorem box36647_3_gram417_run8_eq : (box36647_3_gram417_run0.bind (run row36647Orientation.signs 8 0x425142a621a6a465a26561949154546264526542425142a6)) = box36647_3_gram417_run8 := by decide +kernel

private def box36647_3_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram417_run8.bind (run row36647Orientation.signs 4 0x425142a621a6a465))).map Grid.toRows)
private def box36647_3_gram417_run16 : Option (Grid 11) := box36647_3_gram417_run16Rows.map Grid.ofRows
private theorem box36647_3_gram417_run16_eq : (box36647_3_gram417_run8.bind (run row36647Orientation.signs 4 0x425142a621a6a465)) = box36647_3_gram417_run16 := by decide +kernel

private theorem box36647_3_gram417_run : box36647_3_gram416_left.bind (run row36647Orientation.signs 20 0x425142a621a6a465a26561949154546264526542425142a621a6619464526152425142a621a5a265) = box36647_3_gram417_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x425142a621a6a465a26561949154546264526542425142a621a6619464526152425142a621a5a265 box36647_3_gram417_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x425142a621a6a465a26561949154546264526542425142a6 box36647_3_gram417_run8_eq (box36647_3_gram417_run16_eq))

def box36647_3_gram417 : Tree 11 := .close 20 0x425142a621a6a465a26561949154546264526542425142a621a6619464526152425142a621a5a265
private theorem box36647_3_gram417_checked : box36647_3_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram416_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram417_run (by decide +kernel)

private def box36647_3_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram416_right.bind (run row36647Orientation.signs 8 0x42767694726464727462425121504297769474625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_3_gram418_run0 : Option (Grid 11) := box36647_3_gram418_run0Rows.map Grid.ofRows
private theorem box36647_3_gram418_run0_eq : (box36647_3_gram416_right.bind (run row36647Orientation.signs 8 0x42767694726464727462425121504297769474625062605242514296927621a5a265506276526052)) = box36647_3_gram418_run0 := by decide +kernel

private def box36647_3_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram418_run0.bind (run row36647Orientation.signs 8 0x427676947264647274624251215042977694746250626052))).map Grid.toRows)
private def box36647_3_gram418_run8 : Option (Grid 11) := box36647_3_gram418_run8Rows.map Grid.ofRows
private theorem box36647_3_gram418_run8_eq : (box36647_3_gram418_run0.bind (run row36647Orientation.signs 8 0x427676947264647274624251215042977694746250626052)) = box36647_3_gram418_run8 := by decide +kernel

private def box36647_3_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram418_run8.bind (run row36647Orientation.signs 4 0x4276769472646472))).map Grid.toRows)
private def box36647_3_gram418_run16 : Option (Grid 11) := box36647_3_gram418_run16Rows.map Grid.ofRows
private theorem box36647_3_gram418_run16_eq : (box36647_3_gram418_run8.bind (run row36647Orientation.signs 4 0x4276769472646472)) = box36647_3_gram418_run16 := by decide +kernel

private theorem box36647_3_gram418_run : box36647_3_gram416_right.bind (run row36647Orientation.signs 20 0x42767694726464727462425121504297769474625062605242514296927621a5a265506276526052) = box36647_3_gram418_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42767694726464727462425121504297769474625062605242514296927621a5a265506276526052 box36647_3_gram418_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x427676947264647274624251215042977694746250626052 box36647_3_gram418_run8_eq (box36647_3_gram418_run16_eq))

def box36647_3_gram418 : Tree 11 := .close 20 0x42767694726464727462425121504297769474625062605242514296927621a5a265506276526052
private theorem box36647_3_gram418_checked : box36647_3_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram416_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram418_run (by decide +kernel)

def box36647_3_gram416 : Tree 11 := .split 2 0x91549564 5 6 (144482044541165) box36647_3_gram417 box36647_3_gram418
private theorem box36647_3_gram416_checked : box36647_3_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram415_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram416_run box36647_3_gram416_left_eq box36647_3_gram416_right_eq box36647_3_gram417_checked box36647_3_gram418_checked

private theorem box36647_3_gram419_run : box36647_3_gram415_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram415_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram415_right

private def box36647_3_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram415_right 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram419_left : Option (Grid 11) := box36647_3_gram419_leftRows.map Grid.ofRows
private theorem box36647_3_gram419_left_eq : splitChild? row36647Orientation.signs box36647_3_gram415_right 0 0 5 6 (144482044541165) false = box36647_3_gram419_left := by decide +kernel

private def box36647_3_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram415_right 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram419_right : Option (Grid 11) := box36647_3_gram419_rightRows.map Grid.ofRows
private theorem box36647_3_gram419_right_eq : splitChild? row36647Orientation.signs box36647_3_gram415_right 0 0 5 6 (144482044541165) true = box36647_3_gram419_right := by decide +kernel

private def box36647_3_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram419_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_3_gram420_run0 : Option (Grid 11) := box36647_3_gram420_run0Rows.map Grid.ofRows
private theorem box36647_3_gram420_run0_eq : (box36647_3_gram419_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_3_gram420_run0 := by decide +kernel

private theorem box36647_3_gram420_run : box36647_3_gram419_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_3_gram420_run0 :=
  box36647_3_gram420_run0_eq

def box36647_3_gram420 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_3_gram420_checked : box36647_3_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram419_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram420_run (by decide +kernel)

private def box36647_3_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram419_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a762746254627652615276426542425142a621a5a265619491549562))).map Grid.toRows)
private def box36647_3_gram421_run0 : Option (Grid 11) := box36647_3_gram421_run0Rows.map Grid.ofRows
private theorem box36647_3_gram421_run0_eq : (box36647_3_gram419_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a762746254627652615276426542425142a621a5a265619491549562)) = box36647_3_gram421_run0 := by decide +kernel

private def box36647_3_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram421_run0.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274625462765261527642))).map Grid.toRows)
private def box36647_3_gram421_run8 : Option (Grid 11) := box36647_3_gram421_run8Rows.map Grid.ofRows
private theorem box36647_3_gram421_run8_eq : (box36647_3_gram421_run0.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274625462765261527642)) = box36647_3_gram421_run8 := by decide +kernel

private def box36647_3_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram421_run8.bind (run row36647Orientation.signs 3 0x7164615471a2))).map Grid.toRows)
private def box36647_3_gram421_run16 : Option (Grid 11) := box36647_3_gram421_run16Rows.map Grid.ofRows
private theorem box36647_3_gram421_run16_eq : (box36647_3_gram421_run8.bind (run row36647Orientation.signs 3 0x7164615471a2)) = box36647_3_gram421_run16 := by decide +kernel

private theorem box36647_3_gram421_run : box36647_3_gram419_right.bind (run row36647Orientation.signs 19 0x7164615471a265726472a762746254627652615276426542425142a621a5a265619491549562) = box36647_3_gram421_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7164615471a265726472a762746254627652615276426542425142a621a5a265619491549562 box36647_3_gram421_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x7164615471a265726472a76274625462765261527642 box36647_3_gram421_run8_eq (box36647_3_gram421_run16_eq))

def box36647_3_gram421 : Tree 11 := .close 19 0x7164615471a265726472a762746254627652615276426542425142a621a5a265619491549562
private theorem box36647_3_gram421_checked : box36647_3_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram419_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram421_run (by decide +kernel)

def box36647_3_gram419 : Tree 11 := .split 0 0x0 5 6 (144482044541165) box36647_3_gram420 box36647_3_gram421
private theorem box36647_3_gram419_checked : box36647_3_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram415_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram419_run box36647_3_gram419_left_eq box36647_3_gram419_right_eq box36647_3_gram420_checked box36647_3_gram421_checked

def box36647_3_gram415 : Tree 11 := .split 0 0x0 4 6 (-41571745234832) box36647_3_gram416 box36647_3_gram419
private theorem box36647_3_gram415_checked : box36647_3_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram414_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram415_run box36647_3_gram415_left_eq box36647_3_gram415_right_eq box36647_3_gram416_checked box36647_3_gram419_checked

private def box36647_3_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram414_right.bind (run row36647Orientation.signs 8 0x6152425121505041405150414051504140515041a45140515041))).map Grid.toRows)
private def box36647_3_gram422_run0 : Option (Grid 11) := box36647_3_gram422_run0Rows.map Grid.ofRows
private theorem box36647_3_gram422_run0_eq : (box36647_3_gram414_right.bind (run row36647Orientation.signs 8 0x6152425121505041405150414051504140515041a45140515041)) = box36647_3_gram422_run0 := by decide +kernel

private def box36647_3_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram422_run0.bind (run row36647Orientation.signs 5 0x61524251215050414051))).map Grid.toRows)
private def box36647_3_gram422_run8 : Option (Grid 11) := box36647_3_gram422_run8Rows.map Grid.ofRows
private theorem box36647_3_gram422_run8_eq : (box36647_3_gram422_run0.bind (run row36647Orientation.signs 5 0x61524251215050414051)) = box36647_3_gram422_run8 := by decide +kernel

private theorem box36647_3_gram422_run : box36647_3_gram414_right.bind (run row36647Orientation.signs 13 0x6152425121505041405150414051504140515041a45140515041) = box36647_3_gram422_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6152425121505041405150414051504140515041a45140515041 box36647_3_gram422_run0_eq (box36647_3_gram422_run8_eq)

private def box36647_3_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram422_run8 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram422_left : Option (Grid 11) := box36647_3_gram422_leftRows.map Grid.ofRows
private theorem box36647_3_gram422_left_eq : splitChild? row36647Orientation.signs box36647_3_gram422_run8 0 0 4 6 (-41571745234832) false = box36647_3_gram422_left := by decide +kernel

private def box36647_3_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram422_run8 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram422_right : Option (Grid 11) := box36647_3_gram422_rightRows.map Grid.ofRows
private theorem box36647_3_gram422_right_eq : splitChild? row36647Orientation.signs box36647_3_gram422_run8 0 0 4 6 (-41571745234832) true = box36647_3_gram422_right := by decide +kernel

private def box36647_3_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram422_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_3_gram423_run0 : Option (Grid 11) := box36647_3_gram423_run0Rows.map Grid.ofRows
private theorem box36647_3_gram423_run0_eq : (box36647_3_gram422_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_3_gram423_run0 := by decide +kernel

private theorem box36647_3_gram423_run : box36647_3_gram422_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_3_gram423_run0 :=
  box36647_3_gram423_run0_eq

private def box36647_3_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram423_run0 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram423_left : Option (Grid 11) := box36647_3_gram423_leftRows.map Grid.ofRows
private theorem box36647_3_gram423_left_eq : splitChild? row36647Orientation.signs box36647_3_gram423_run0 0 0 5 6 (144482044541165) false = box36647_3_gram423_left := by decide +kernel

private def box36647_3_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram423_run0 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram423_right : Option (Grid 11) := box36647_3_gram423_rightRows.map Grid.ofRows
private theorem box36647_3_gram423_right_eq : splitChild? row36647Orientation.signs box36647_3_gram423_run0 0 0 5 6 (144482044541165) true = box36647_3_gram423_right := by decide +kernel

private def box36647_3_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram423_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_3_gram424_run0 : Option (Grid 11) := box36647_3_gram424_run0Rows.map Grid.ofRows
private theorem box36647_3_gram424_run0_eq : (box36647_3_gram423_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_3_gram424_run0 := by decide +kernel

private theorem box36647_3_gram424_run : box36647_3_gram423_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_3_gram424_run0 :=
  box36647_3_gram424_run0_eq

private def box36647_3_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram424_run0 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram424_left : Option (Grid 11) := box36647_3_gram424_leftRows.map Grid.ofRows
private theorem box36647_3_gram424_left_eq : splitChild? row36647Orientation.signs box36647_3_gram424_run0 0 0 4 5 (170209619367749) false = box36647_3_gram424_left := by decide +kernel

private def box36647_3_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram424_run0 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram424_right : Option (Grid 11) := box36647_3_gram424_rightRows.map Grid.ofRows
private theorem box36647_3_gram424_right_eq : splitChild? row36647Orientation.signs box36647_3_gram424_run0 0 0 4 5 (170209619367749) true = box36647_3_gram424_right := by decide +kernel

private def box36647_3_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram424_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a4626452615265424251))).map Grid.toRows)
private def box36647_3_gram425_run0 : Option (Grid 11) := box36647_3_gram425_run0Rows.map Grid.ofRows
private theorem box36647_3_gram425_run0_eq : (box36647_3_gram424_left.bind (run row36647Orientation.signs 8 0x61a46194a1649154a4626452615265424251)) = box36647_3_gram425_run0 := by decide +kernel

private def box36647_3_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram425_run0.bind (run row36647Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box36647_3_gram425_run8 : Option (Grid 11) := box36647_3_gram425_run8Rows.map Grid.ofRows
private theorem box36647_3_gram425_run8_eq : (box36647_3_gram425_run0.bind (run row36647Orientation.signs 1 0x61a4)) = box36647_3_gram425_run8 := by decide +kernel

private theorem box36647_3_gram425_run : box36647_3_gram424_left.bind (run row36647Orientation.signs 9 0x61a46194a1649154a4626452615265424251) = box36647_3_gram425_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x61a46194a1649154a4626452615265424251 box36647_3_gram425_run0_eq (box36647_3_gram425_run8_eq)

def box36647_3_gram425 : Tree 11 := .close 9 0x61a46194a1649154a4626452615265424251
private theorem box36647_3_gram425_checked : box36647_3_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram424_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram425_run (by decide +kernel)

private def box36647_3_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram424_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_3_gram426_run0 : Option (Grid 11) := box36647_3_gram426_run0Rows.map Grid.ofRows
private theorem box36647_3_gram426_run0_eq : (box36647_3_gram424_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_3_gram426_run0 := by decide +kernel

private theorem box36647_3_gram426_run : box36647_3_gram424_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_3_gram426_run0 :=
  box36647_3_gram426_run0_eq

def box36647_3_gram426 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_3_gram426_checked : box36647_3_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram424_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram426_run (by decide +kernel)

def box36647_3_gram424 : Tree 11 := .split 3 0x42a6a2656152 4 5 (170209619367749) box36647_3_gram425 box36647_3_gram426
private theorem box36647_3_gram424_checked : box36647_3_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram423_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram424_run box36647_3_gram424_left_eq box36647_3_gram424_right_eq box36647_3_gram425_checked box36647_3_gram426_checked

private def box36647_3_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram423_right.bind (run row36647Orientation.signs 4 0x95a642a5a2657652))).map Grid.toRows)
private def box36647_3_gram427_run0 : Option (Grid 11) := box36647_3_gram427_run0Rows.map Grid.ofRows
private theorem box36647_3_gram427_run0_eq : (box36647_3_gram423_right.bind (run row36647Orientation.signs 4 0x95a642a5a2657652)) = box36647_3_gram427_run0 := by decide +kernel

private theorem box36647_3_gram427_run : box36647_3_gram423_right.bind (run row36647Orientation.signs 4 0x95a642a5a2657652) = box36647_3_gram427_run0 :=
  box36647_3_gram427_run0_eq

private def box36647_3_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram427_run0 0 0 4 5 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram427_left : Option (Grid 11) := box36647_3_gram427_leftRows.map Grid.ofRows
private theorem box36647_3_gram427_left_eq : splitChild? row36647Orientation.signs box36647_3_gram427_run0 0 0 4 5 (170209619367749) false = box36647_3_gram427_left := by decide +kernel

private def box36647_3_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram427_run0 0 0 4 5 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram427_right : Option (Grid 11) := box36647_3_gram427_rightRows.map Grid.ofRows
private theorem box36647_3_gram427_right_eq : splitChild? row36647Orientation.signs box36647_3_gram427_run0 0 0 4 5 (170209619367749) true = box36647_3_gram427_right := by decide +kernel

private def box36647_3_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram427_left.bind (run row36647Orientation.signs 8 0x764242514276217642a561a421a476946194a26491547154746274514251))).map Grid.toRows)
private def box36647_3_gram428_run0 : Option (Grid 11) := box36647_3_gram428_run0Rows.map Grid.ofRows
private theorem box36647_3_gram428_run0_eq : (box36647_3_gram427_left.bind (run row36647Orientation.signs 8 0x764242514276217642a561a421a476946194a26491547154746274514251)) = box36647_3_gram428_run0 := by decide +kernel

private def box36647_3_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram428_run0.bind (run row36647Orientation.signs 7 0x764242514276217642a561a421a4))).map Grid.toRows)
private def box36647_3_gram428_run8 : Option (Grid 11) := box36647_3_gram428_run8Rows.map Grid.ofRows
private theorem box36647_3_gram428_run8_eq : (box36647_3_gram428_run0.bind (run row36647Orientation.signs 7 0x764242514276217642a561a421a4)) = box36647_3_gram428_run8 := by decide +kernel

private theorem box36647_3_gram428_run : box36647_3_gram427_left.bind (run row36647Orientation.signs 15 0x764242514276217642a561a421a476946194a26491547154746274514251) = box36647_3_gram428_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x764242514276217642a561a421a476946194a26491547154746274514251 box36647_3_gram428_run0_eq (box36647_3_gram428_run8_eq)

def box36647_3_gram428 : Tree 11 := .close 15 0x764242514276217642a561a421a476946194a26491547154746274514251
private theorem box36647_3_gram428_checked : box36647_3_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram427_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram428_run (by decide +kernel)

private def box36647_3_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram427_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451))).map Grid.toRows)
private def box36647_3_gram429_run0 : Option (Grid 11) := box36647_3_gram429_run0Rows.map Grid.ofRows
private theorem box36647_3_gram429_run0_eq : (box36647_3_gram427_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451)) = box36647_3_gram429_run0 := by decide +kernel

private theorem box36647_3_gram429_run : box36647_3_gram427_right.bind (run row36647Orientation.signs 7 0x42a5a26442a1425142a521a4a451) = box36647_3_gram429_run0 :=
  box36647_3_gram429_run0_eq

def box36647_3_gram429 : Tree 11 := .close 7 0x42a5a26442a1425142a521a4a451
private theorem box36647_3_gram429_checked : box36647_3_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram427_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram429_run (by decide +kernel)

def box36647_3_gram427 : Tree 11 := .split 4 0x95a642a5a2657652 4 5 (170209619367749) box36647_3_gram428 box36647_3_gram429
private theorem box36647_3_gram427_checked : box36647_3_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram423_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram427_run box36647_3_gram427_left_eq box36647_3_gram427_right_eq box36647_3_gram428_checked box36647_3_gram429_checked

def box36647_3_gram423 : Tree 11 := .split 1 0x6194 5 6 (144482044541165) box36647_3_gram424 box36647_3_gram427
private theorem box36647_3_gram423_checked : box36647_3_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram422_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram423_run box36647_3_gram423_left_eq box36647_3_gram423_right_eq box36647_3_gram424_checked box36647_3_gram427_checked

private def box36647_3_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram422_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_3_gram430_run0 : Option (Grid 11) := box36647_3_gram430_run0Rows.map Grid.ofRows
private theorem box36647_3_gram430_run0_eq : (box36647_3_gram422_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_3_gram430_run0 := by decide +kernel

private theorem box36647_3_gram430_run : box36647_3_gram422_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_3_gram430_run0 :=
  box36647_3_gram430_run0_eq

private def box36647_3_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram430_run0 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram430_left : Option (Grid 11) := box36647_3_gram430_leftRows.map Grid.ofRows
private theorem box36647_3_gram430_left_eq : splitChild? row36647Orientation.signs box36647_3_gram430_run0 0 0 5 6 (144482044541165) false = box36647_3_gram430_left := by decide +kernel

private def box36647_3_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram430_run0 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram430_right : Option (Grid 11) := box36647_3_gram430_rightRows.map Grid.ofRows
private theorem box36647_3_gram430_right_eq : splitChild? row36647Orientation.signs box36647_3_gram430_run0 0 0 5 6 (144482044541165) true = box36647_3_gram430_right := by decide +kernel

private def box36647_3_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram430_left.bind (run row36647Orientation.signs 7 0x654254a1a46142a6a26561a46152))).map Grid.toRows)
private def box36647_3_gram431_run0 : Option (Grid 11) := box36647_3_gram431_run0Rows.map Grid.ofRows
private theorem box36647_3_gram431_run0_eq : (box36647_3_gram430_left.bind (run row36647Orientation.signs 7 0x654254a1a46142a6a26561a46152)) = box36647_3_gram431_run0 := by decide +kernel

private theorem box36647_3_gram431_run : box36647_3_gram430_left.bind (run row36647Orientation.signs 7 0x654254a1a46142a6a26561a46152) = box36647_3_gram431_run0 :=
  box36647_3_gram431_run0_eq

def box36647_3_gram431 : Tree 11 := .close 7 0x654254a1a46142a6a26561a46152
private theorem box36647_3_gram431_checked : box36647_3_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram430_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram431_run (by decide +kernel)

private def box36647_3_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram430_right.bind (run row36647Orientation.signs 8 0x76527642654242a1427642a521a4a26442a6a2657652))).map Grid.toRows)
private def box36647_3_gram432_run0 : Option (Grid 11) := box36647_3_gram432_run0Rows.map Grid.ofRows
private theorem box36647_3_gram432_run0_eq : (box36647_3_gram430_right.bind (run row36647Orientation.signs 8 0x76527642654242a1427642a521a4a26442a6a2657652)) = box36647_3_gram432_run0 := by decide +kernel

private def box36647_3_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram432_run0.bind (run row36647Orientation.signs 3 0x765276426542))).map Grid.toRows)
private def box36647_3_gram432_run8 : Option (Grid 11) := box36647_3_gram432_run8Rows.map Grid.ofRows
private theorem box36647_3_gram432_run8_eq : (box36647_3_gram432_run0.bind (run row36647Orientation.signs 3 0x765276426542)) = box36647_3_gram432_run8 := by decide +kernel

private theorem box36647_3_gram432_run : box36647_3_gram430_right.bind (run row36647Orientation.signs 11 0x76527642654242a1427642a521a4a26442a6a2657652) = box36647_3_gram432_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x76527642654242a1427642a521a4a26442a6a2657652 box36647_3_gram432_run0_eq (box36647_3_gram432_run8_eq)

def box36647_3_gram432 : Tree 11 := .close 11 0x76527642654242a1427642a521a4a26442a6a2657652
private theorem box36647_3_gram432_checked : box36647_3_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram430_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram432_run (by decide +kernel)

def box36647_3_gram430 : Tree 11 := .split 4 0x6194915495419564 5 6 (144482044541165) box36647_3_gram431 box36647_3_gram432
private theorem box36647_3_gram430_checked : box36647_3_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram422_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram430_run box36647_3_gram430_left_eq box36647_3_gram430_right_eq box36647_3_gram431_checked box36647_3_gram432_checked

def box36647_3_gram422 : Tree 11 := .split 13 0x6152425121505041405150414051504140515041a45140515041 4 6 (-41571745234832) box36647_3_gram423 box36647_3_gram430
private theorem box36647_3_gram422_checked : box36647_3_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram414_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram422_run box36647_3_gram422_left_eq box36647_3_gram422_right_eq box36647_3_gram423_checked box36647_3_gram430_checked

def box36647_3_gram414 : Tree 11 := .split 0 0x0 4 5 (144482044541165) box36647_3_gram415 box36647_3_gram422
private theorem box36647_3_gram414_checked : box36647_3_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram406_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram414_run box36647_3_gram414_left_eq box36647_3_gram414_right_eq box36647_3_gram415_checked box36647_3_gram422_checked

def box36647_3_gram406 : Tree 11 := .split 0 0x0 5 6 (93026894887998) box36647_3_gram407 box36647_3_gram414
theorem box36647_3_gram406_checked : box36647_3_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram282_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram406_run box36647_3_gram406_left_eq box36647_3_gram406_right_eq box36647_3_gram407_checked box36647_3_gram414_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

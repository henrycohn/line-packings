module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram402_run : box36647_8_gram328_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram328_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram328_right

private def box36647_8_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram328_right 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram402_left : Option (Grid 11) := box36647_8_gram402_leftRows.map Grid.ofRows
private theorem box36647_8_gram402_left_eq : splitChild? row36647Orientation.signs box36647_8_gram328_right 0 0 5 6 (147595126341609) false = box36647_8_gram402_left := by decide +kernel

private def box36647_8_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram328_right 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram402_right : Option (Grid 11) := box36647_8_gram402_rightRows.map Grid.ofRows
private theorem box36647_8_gram402_right_eq : splitChild? row36647Orientation.signs box36647_8_gram328_right 0 0 5 6 (147595126341609) true = box36647_8_gram402_right := by decide +kernel

private def box36647_8_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram402_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_8_gram403_run0 : Option (Grid 11) := box36647_8_gram403_run0Rows.map Grid.ofRows
private theorem box36647_8_gram403_run0_eq : (box36647_8_gram402_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_8_gram403_run0 := by decide +kernel

private theorem box36647_8_gram403_run : box36647_8_gram402_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_8_gram403_run0 :=
  box36647_8_gram403_run0_eq

private def box36647_8_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram403_run0 0 0 4 5 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram403_left : Option (Grid 11) := box36647_8_gram403_leftRows.map Grid.ofRows
private theorem box36647_8_gram403_left_eq : splitChild? row36647Orientation.signs box36647_8_gram403_run0 0 0 4 5 (71858036567557) false = box36647_8_gram403_left := by decide +kernel

private def box36647_8_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram403_run0 0 0 4 5 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram403_right : Option (Grid 11) := box36647_8_gram403_rightRows.map Grid.ofRows
private theorem box36647_8_gram403_right_eq : splitChild? row36647Orientation.signs box36647_8_gram403_run0 0 0 4 5 (71858036567557) true = box36647_8_gram403_right := by decide +kernel

private def box36647_8_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram403_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram404_run0 : Option (Grid 11) := box36647_8_gram404_run0Rows.map Grid.ofRows
private theorem box36647_8_gram404_run0_eq : (box36647_8_gram403_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram404_run0 := by decide +kernel

private theorem box36647_8_gram404_run : box36647_8_gram403_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram404_run0 :=
  box36647_8_gram404_run0_eq

private def box36647_8_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram404_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram404_left : Option (Grid 11) := box36647_8_gram404_leftRows.map Grid.ofRows
private theorem box36647_8_gram404_left_eq : splitChild? row36647Orientation.signs box36647_8_gram404_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram404_left := by decide +kernel

private def box36647_8_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram404_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram404_right : Option (Grid 11) := box36647_8_gram404_rightRows.map Grid.ofRows
private theorem box36647_8_gram404_right_eq : splitChild? row36647Orientation.signs box36647_8_gram404_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram404_right := by decide +kernel

private def box36647_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram404_left.bind (run row36647Orientation.signs 8 0x654242656542425121a66194915442a69564))).map Grid.toRows)
private def box36647_8_gram405_run0 : Option (Grid 11) := box36647_8_gram405_run0Rows.map Grid.ofRows
private theorem box36647_8_gram405_run0_eq : (box36647_8_gram404_left.bind (run row36647Orientation.signs 8 0x654242656542425121a66194915442a69564)) = box36647_8_gram405_run0 := by decide +kernel

private def box36647_8_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram405_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram405_run8 : Option (Grid 11) := box36647_8_gram405_run8Rows.map Grid.ofRows
private theorem box36647_8_gram405_run8_eq : (box36647_8_gram405_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram405_run8 := by decide +kernel

private theorem box36647_8_gram405_run : box36647_8_gram404_left.bind (run row36647Orientation.signs 9 0x654242656542425121a66194915442a69564) = box36647_8_gram405_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654242656542425121a66194915442a69564 box36647_8_gram405_run0_eq (box36647_8_gram405_run8_eq)

def box36647_8_gram405 : Tree 11 := .close 9 0x654242656542425121a66194915442a69564
private theorem box36647_8_gram405_checked : box36647_8_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram404_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram405_run (by decide +kernel)

private def box36647_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram404_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465))).map Grid.toRows)
private def box36647_8_gram406_run0 : Option (Grid 11) := box36647_8_gram406_run0Rows.map Grid.ofRows
private theorem box36647_8_gram406_run0_eq : (box36647_8_gram404_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465)) = box36647_8_gram406_run0 := by decide +kernel

private theorem box36647_8_gram406_run : box36647_8_gram404_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465) = box36647_8_gram406_run0 :=
  box36647_8_gram406_run0_eq

def box36647_8_gram406 : Tree 11 := .close 4 0x6452654242a6a465
private theorem box36647_8_gram406_checked : box36647_8_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram406_run (by decide +kernel)

def box36647_8_gram404 : Tree 11 := .split 1 0x4251 4 6 (-122349429750259) box36647_8_gram405 box36647_8_gram406
private theorem box36647_8_gram404_checked : box36647_8_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram403_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram404_run box36647_8_gram404_left_eq box36647_8_gram404_right_eq box36647_8_gram405_checked box36647_8_gram406_checked

private theorem box36647_8_gram407_run : box36647_8_gram403_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram403_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram403_right

private def box36647_8_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram403_right 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram407_left : Option (Grid 11) := box36647_8_gram407_leftRows.map Grid.ofRows
private theorem box36647_8_gram407_left_eq : splitChild? row36647Orientation.signs box36647_8_gram403_right 0 0 4 6 (-122349429750259) false = box36647_8_gram407_left := by decide +kernel

private def box36647_8_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram403_right 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram407_right : Option (Grid 11) := box36647_8_gram407_rightRows.map Grid.ofRows
private theorem box36647_8_gram407_right_eq : splitChild? row36647Orientation.signs box36647_8_gram403_right 0 0 4 6 (-122349429750259) true = box36647_8_gram407_right := by decide +kernel

private def box36647_8_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram407_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_8_gram408_run0 : Option (Grid 11) := box36647_8_gram408_run0Rows.map Grid.ofRows
private theorem box36647_8_gram408_run0_eq : (box36647_8_gram407_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_8_gram408_run0 := by decide +kernel

private theorem box36647_8_gram408_run : box36647_8_gram407_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_8_gram408_run0 :=
  box36647_8_gram408_run0_eq

private def box36647_8_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram408_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram408_left : Option (Grid 11) := box36647_8_gram408_leftRows.map Grid.ofRows
private theorem box36647_8_gram408_left_eq : splitChild? row36647Orientation.signs box36647_8_gram408_run0 0 0 5 6 (122349429750258) false = box36647_8_gram408_left := by decide +kernel

private def box36647_8_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram408_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram408_right : Option (Grid 11) := box36647_8_gram408_rightRows.map Grid.ofRows
private theorem box36647_8_gram408_right_eq : splitChild? row36647Orientation.signs box36647_8_gram408_run0 0 0 5 6 (122349429750258) true = box36647_8_gram408_right := by decide +kernel

private def box36647_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram408_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265))).map Grid.toRows)
private def box36647_8_gram409_run0 : Option (Grid 11) := box36647_8_gram409_run0Rows.map Grid.ofRows
private theorem box36647_8_gram409_run0_eq : (box36647_8_gram408_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265)) = box36647_8_gram409_run0 := by decide +kernel

private theorem box36647_8_gram409_run : box36647_8_gram408_left.bind (run row36647Orientation.signs 5 0x6542425121a5a2654265) = box36647_8_gram409_run0 :=
  box36647_8_gram409_run0_eq

def box36647_8_gram409 : Tree 11 := .close 5 0x6542425121a5a2654265
private theorem box36647_8_gram409_checked : box36647_8_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram408_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram409_run (by decide +kernel)

private def box36647_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram408_right.bind (run row36647Orientation.signs 8 0x54214265216561a421a461949154a462a45264526542425142a621a5a465a2659564))).map Grid.toRows)
private def box36647_8_gram410_run0 : Option (Grid 11) := box36647_8_gram410_run0Rows.map Grid.ofRows
private theorem box36647_8_gram410_run0_eq : (box36647_8_gram408_right.bind (run row36647Orientation.signs 8 0x54214265216561a421a461949154a462a45264526542425142a621a5a465a2659564)) = box36647_8_gram410_run0 := by decide +kernel

private def box36647_8_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram410_run0.bind (run row36647Orientation.signs 8 0x54214265216561a421a461949154a462a452))).map Grid.toRows)
private def box36647_8_gram410_run8 : Option (Grid 11) := box36647_8_gram410_run8Rows.map Grid.ofRows
private theorem box36647_8_gram410_run8_eq : (box36647_8_gram410_run0.bind (run row36647Orientation.signs 8 0x54214265216561a421a461949154a462a452)) = box36647_8_gram410_run8 := by decide +kernel

private def box36647_8_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram410_run8.bind (run row36647Orientation.signs 1 0x5421))).map Grid.toRows)
private def box36647_8_gram410_run16 : Option (Grid 11) := box36647_8_gram410_run16Rows.map Grid.ofRows
private theorem box36647_8_gram410_run16_eq : (box36647_8_gram410_run8.bind (run row36647Orientation.signs 1 0x5421)) = box36647_8_gram410_run16 := by decide +kernel

private theorem box36647_8_gram410_run : box36647_8_gram408_right.bind (run row36647Orientation.signs 17 0x54214265216561a421a461949154a462a45264526542425142a621a5a465a2659564) = box36647_8_gram410_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x54214265216561a421a461949154a462a45264526542425142a621a5a465a2659564 box36647_8_gram410_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x54214265216561a421a461949154a462a452 box36647_8_gram410_run8_eq (box36647_8_gram410_run16_eq))

def box36647_8_gram410 : Tree 11 := .close 17 0x54214265216561a421a461949154a462a45264526542425142a621a5a465a2659564
private theorem box36647_8_gram410_checked : box36647_8_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram408_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram410_run (by decide +kernel)

def box36647_8_gram408 : Tree 11 := .split 1 0x42a6 5 6 (122349429750258) box36647_8_gram409 box36647_8_gram410
private theorem box36647_8_gram408_checked : box36647_8_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram407_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram408_run box36647_8_gram408_left_eq box36647_8_gram408_right_eq box36647_8_gram409_checked box36647_8_gram410_checked

private def box36647_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram407_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_8_gram411_run0 : Option (Grid 11) := box36647_8_gram411_run0Rows.map Grid.ofRows
private theorem box36647_8_gram411_run0_eq : (box36647_8_gram407_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564)) = box36647_8_gram411_run0 := by decide +kernel

private def box36647_8_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram411_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram411_run8 : Option (Grid 11) := box36647_8_gram411_run8Rows.map Grid.ofRows
private theorem box36647_8_gram411_run8_eq : (box36647_8_gram411_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram411_run8 := by decide +kernel

private theorem box36647_8_gram411_run : box36647_8_gram407_right.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a4659564) = box36647_8_gram411_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a4659564 box36647_8_gram411_run0_eq (box36647_8_gram411_run8_eq)

def box36647_8_gram411 : Tree 11 := .close 9 0x6542425121a642656194915442a6a4659564
private theorem box36647_8_gram411_checked : box36647_8_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram407_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram411_run (by decide +kernel)

def box36647_8_gram407 : Tree 11 := .split 0 0x0 4 6 (-122349429750259) box36647_8_gram408 box36647_8_gram411
private theorem box36647_8_gram407_checked : box36647_8_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram403_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram407_run box36647_8_gram407_left_eq box36647_8_gram407_right_eq box36647_8_gram408_checked box36647_8_gram411_checked

def box36647_8_gram403 : Tree 11 := .split 3 0x615221a5a265 4 5 (71858036567557) box36647_8_gram404 box36647_8_gram407
private theorem box36647_8_gram403_checked : box36647_8_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram402_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram403_run box36647_8_gram403_left_eq box36647_8_gram403_right_eq box36647_8_gram404_checked box36647_8_gram407_checked

private def box36647_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram402_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a26550627652))).map Grid.toRows)
private def box36647_8_gram412_run0 : Option (Grid 11) := box36647_8_gram412_run0Rows.map Grid.ofRows
private theorem box36647_8_gram412_run0_eq : (box36647_8_gram402_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a26550627652)) = box36647_8_gram412_run0 := by decide +kernel

private def box36647_8_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram412_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_8_gram412_run8 : Option (Grid 11) := box36647_8_gram412_run8Rows.map Grid.ofRows
private theorem box36647_8_gram412_run8_eq : (box36647_8_gram412_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_8_gram412_run8 := by decide +kernel

private theorem box36647_8_gram412_run : box36647_8_gram402_right.bind (run row36647Orientation.signs 9 0x215050626052506260529276a26550627652) = box36647_8_gram412_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x215050626052506260529276a26550627652 box36647_8_gram412_run0_eq (box36647_8_gram412_run8_eq)

private def box36647_8_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram412_run8 0 0 4 5 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram412_left : Option (Grid 11) := box36647_8_gram412_leftRows.map Grid.ofRows
private theorem box36647_8_gram412_left_eq : splitChild? row36647Orientation.signs box36647_8_gram412_run8 0 0 4 5 (71858036567557) false = box36647_8_gram412_left := by decide +kernel

private def box36647_8_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram412_run8 0 0 4 5 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram412_right : Option (Grid 11) := box36647_8_gram412_rightRows.map Grid.ofRows
private theorem box36647_8_gram412_right_eq : splitChild? row36647Orientation.signs box36647_8_gram412_run8 0 0 4 5 (71858036567557) true = box36647_8_gram412_right := by decide +kernel

private def box36647_8_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram412_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram413_run0 : Option (Grid 11) := box36647_8_gram413_run0Rows.map Grid.ofRows
private theorem box36647_8_gram413_run0_eq : (box36647_8_gram412_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram413_run0 := by decide +kernel

private theorem box36647_8_gram413_run : box36647_8_gram412_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram413_run0 :=
  box36647_8_gram413_run0_eq

private def box36647_8_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram413_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram413_left : Option (Grid 11) := box36647_8_gram413_leftRows.map Grid.ofRows
private theorem box36647_8_gram413_left_eq : splitChild? row36647Orientation.signs box36647_8_gram413_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram413_left := by decide +kernel

private def box36647_8_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram413_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram413_right : Option (Grid 11) := box36647_8_gram413_rightRows.map Grid.ofRows
private theorem box36647_8_gram413_right_eq : splitChild? row36647Orientation.signs box36647_8_gram413_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram413_right := by decide +kernel

private def box36647_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram413_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_8_gram414_run0 : Option (Grid 11) := box36647_8_gram414_run0Rows.map Grid.ofRows
private theorem box36647_8_gram414_run0_eq : (box36647_8_gram413_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_8_gram414_run0 := by decide +kernel

private theorem box36647_8_gram414_run : box36647_8_gram413_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_8_gram414_run0 :=
  box36647_8_gram414_run0_eq

private def box36647_8_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram414_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram414_left : Option (Grid 11) := box36647_8_gram414_leftRows.map Grid.ofRows
private theorem box36647_8_gram414_left_eq : splitChild? row36647Orientation.signs box36647_8_gram414_run0 0 0 5 6 (172840822932959) false = box36647_8_gram414_left := by decide +kernel

private def box36647_8_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram414_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram414_right : Option (Grid 11) := box36647_8_gram414_rightRows.map Grid.ofRows
private theorem box36647_8_gram414_right_eq : splitChild? row36647Orientation.signs box36647_8_gram414_run0 0 0 5 6 (172840822932959) true = box36647_8_gram414_right := by decide +kernel

private def box36647_8_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram414_left.bind (run row36647Orientation.signs 8 0x62545462645265424265429692a1425121a5a265))).map Grid.toRows)
private def box36647_8_gram415_run0 : Option (Grid 11) := box36647_8_gram415_run0Rows.map Grid.ofRows
private theorem box36647_8_gram415_run0_eq : (box36647_8_gram414_left.bind (run row36647Orientation.signs 8 0x62545462645265424265429692a1425121a5a265)) = box36647_8_gram415_run0 := by decide +kernel

private def box36647_8_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram415_run0.bind (run row36647Orientation.signs 2 0x62545462))).map Grid.toRows)
private def box36647_8_gram415_run8 : Option (Grid 11) := box36647_8_gram415_run8Rows.map Grid.ofRows
private theorem box36647_8_gram415_run8_eq : (box36647_8_gram415_run0.bind (run row36647Orientation.signs 2 0x62545462)) = box36647_8_gram415_run8 := by decide +kernel

private theorem box36647_8_gram415_run : box36647_8_gram414_left.bind (run row36647Orientation.signs 10 0x62545462645265424265429692a1425121a5a265) = box36647_8_gram415_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x62545462645265424265429692a1425121a5a265 box36647_8_gram415_run0_eq (box36647_8_gram415_run8_eq)

def box36647_8_gram415 : Tree 11 := .close 10 0x62545462645265424265429692a1425121a5a265
private theorem box36647_8_gram415_checked : box36647_8_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram414_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram415_run (by decide +kernel)

private def box36647_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram414_right.bind (run row36647Orientation.signs 8 0x92646452425121a9429692a1a9616194a9649154a452615242514296927621a5a26595647652))).map Grid.toRows)
private def box36647_8_gram416_run0 : Option (Grid 11) := box36647_8_gram416_run0Rows.map Grid.ofRows
private theorem box36647_8_gram416_run0_eq : (box36647_8_gram414_right.bind (run row36647Orientation.signs 8 0x92646452425121a9429692a1a9616194a9649154a452615242514296927621a5a26595647652)) = box36647_8_gram416_run0 := by decide +kernel

private def box36647_8_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram416_run0.bind (run row36647Orientation.signs 8 0x92646452425121a9429692a1a9616194a9649154a452))).map Grid.toRows)
private def box36647_8_gram416_run8 : Option (Grid 11) := box36647_8_gram416_run8Rows.map Grid.ofRows
private theorem box36647_8_gram416_run8_eq : (box36647_8_gram416_run0.bind (run row36647Orientation.signs 8 0x92646452425121a9429692a1a9616194a9649154a452)) = box36647_8_gram416_run8 := by decide +kernel

private def box36647_8_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram416_run8.bind (run row36647Orientation.signs 3 0x926464524251))).map Grid.toRows)
private def box36647_8_gram416_run16 : Option (Grid 11) := box36647_8_gram416_run16Rows.map Grid.ofRows
private theorem box36647_8_gram416_run16_eq : (box36647_8_gram416_run8.bind (run row36647Orientation.signs 3 0x926464524251)) = box36647_8_gram416_run16 := by decide +kernel

private theorem box36647_8_gram416_run : box36647_8_gram414_right.bind (run row36647Orientation.signs 19 0x92646452425121a9429692a1a9616194a9649154a452615242514296927621a5a26595647652) = box36647_8_gram416_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x92646452425121a9429692a1a9616194a9649154a452615242514296927621a5a26595647652 box36647_8_gram416_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x92646452425121a9429692a1a9616194a9649154a452 box36647_8_gram416_run8_eq (box36647_8_gram416_run16_eq))

def box36647_8_gram416 : Tree 11 := .close 19 0x92646452425121a9429692a1a9616194a9649154a452615242514296927621a5a26595647652
private theorem box36647_8_gram416_checked : box36647_8_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram414_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram416_run (by decide +kernel)

def box36647_8_gram414 : Tree 11 := .split 3 0x9154a9649564 5 6 (172840822932959) box36647_8_gram415 box36647_8_gram416
private theorem box36647_8_gram414_checked : box36647_8_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram413_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram414_run box36647_8_gram414_left_eq box36647_8_gram414_right_eq box36647_8_gram415_checked box36647_8_gram416_checked

private def box36647_8_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram413_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_8_gram417_run0 : Option (Grid 11) := box36647_8_gram417_run0Rows.map Grid.ofRows
private theorem box36647_8_gram417_run0_eq : (box36647_8_gram413_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_8_gram417_run0 := by decide +kernel

private theorem box36647_8_gram417_run : box36647_8_gram413_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_8_gram417_run0 :=
  box36647_8_gram417_run0_eq

private def box36647_8_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram417_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram417_left : Option (Grid 11) := box36647_8_gram417_leftRows.map Grid.ofRows
private theorem box36647_8_gram417_left_eq : splitChild? row36647Orientation.signs box36647_8_gram417_run0 0 0 5 6 (172840822932959) false = box36647_8_gram417_left := by decide +kernel

private def box36647_8_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram417_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram417_right : Option (Grid 11) := box36647_8_gram417_rightRows.map Grid.ofRows
private theorem box36647_8_gram417_right_eq : splitChild? row36647Orientation.signs box36647_8_gram417_run0 0 0 5 6 (172840822932959) true = box36647_8_gram417_right := by decide +kernel

private def box36647_8_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram417_left.bind (run row36647Orientation.signs 3 0x42a6a4654265))).map Grid.toRows)
private def box36647_8_gram418_run0 : Option (Grid 11) := box36647_8_gram418_run0Rows.map Grid.ofRows
private theorem box36647_8_gram418_run0_eq : (box36647_8_gram417_left.bind (run row36647Orientation.signs 3 0x42a6a4654265)) = box36647_8_gram418_run0 := by decide +kernel

private theorem box36647_8_gram418_run : box36647_8_gram417_left.bind (run row36647Orientation.signs 3 0x42a6a4654265) = box36647_8_gram418_run0 :=
  box36647_8_gram418_run0_eq

def box36647_8_gram418 : Tree 11 := .close 3 0x42a6a4654265
private theorem box36647_8_gram418_checked : box36647_8_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram417_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram418_run (by decide +kernel)

private def box36647_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram417_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652))).map Grid.toRows)
private def box36647_8_gram419_run0 : Option (Grid 11) := box36647_8_gram419_run0Rows.map Grid.ofRows
private theorem box36647_8_gram419_run0_eq : (box36647_8_gram417_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652)) = box36647_8_gram419_run0 := by decide +kernel

private theorem box36647_8_gram419_run : box36647_8_gram417_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652) = box36647_8_gram419_run0 :=
  box36647_8_gram419_run0_eq

def box36647_8_gram419 : Tree 11 := .close 8 0x65424251427621a5a265769474627652
private theorem box36647_8_gram419_checked : box36647_8_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram417_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram419_run (by decide +kernel)

def box36647_8_gram417 : Tree 11 := .split 1 0x4296 5 6 (172840822932959) box36647_8_gram418 box36647_8_gram419
private theorem box36647_8_gram417_checked : box36647_8_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram413_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram417_run box36647_8_gram417_left_eq box36647_8_gram417_right_eq box36647_8_gram418_checked box36647_8_gram419_checked

def box36647_8_gram413 : Tree 11 := .split 1 0x4251 4 6 (-122349429750259) box36647_8_gram414 box36647_8_gram417
private theorem box36647_8_gram413_checked : box36647_8_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram413_run box36647_8_gram413_left_eq box36647_8_gram413_right_eq box36647_8_gram414_checked box36647_8_gram417_checked

private def box36647_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram412_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram420_run0 : Option (Grid 11) := box36647_8_gram420_run0Rows.map Grid.ofRows
private theorem box36647_8_gram420_run0_eq : (box36647_8_gram412_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram420_run0 := by decide +kernel

private theorem box36647_8_gram420_run : box36647_8_gram412_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram420_run0 :=
  box36647_8_gram420_run0_eq

private def box36647_8_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram420_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram420_left : Option (Grid 11) := box36647_8_gram420_leftRows.map Grid.ofRows
private theorem box36647_8_gram420_left_eq : splitChild? row36647Orientation.signs box36647_8_gram420_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram420_left := by decide +kernel

private def box36647_8_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram420_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram420_right : Option (Grid 11) := box36647_8_gram420_rightRows.map Grid.ofRows
private theorem box36647_8_gram420_right_eq : splitChild? row36647Orientation.signs box36647_8_gram420_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram420_right := by decide +kernel

private def box36647_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram420_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a964925491549562a452429692544296925442969254429692a19154a9649564))).map Grid.toRows)
private def box36647_8_gram421_run0 : Option (Grid 11) := box36647_8_gram421_run0Rows.map Grid.ofRows
private theorem box36647_8_gram421_run0_eq : (box36647_8_gram420_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a964925491549562a452429692544296925442969254429692a19154a9649564)) = box36647_8_gram421_run0 := by decide +kernel

private def box36647_8_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram421_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a964925491549562a452429692544296))).map Grid.toRows)
private def box36647_8_gram421_run8 : Option (Grid 11) := box36647_8_gram421_run8Rows.map Grid.ofRows
private theorem box36647_8_gram421_run8_eq : (box36647_8_gram421_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a964925491549562a452429692544296)) = box36647_8_gram421_run8 := by decide +kernel

private def box36647_8_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram421_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296))).map Grid.toRows)
private def box36647_8_gram421_run16 : Option (Grid 11) := box36647_8_gram421_run16Rows.map Grid.ofRows
private theorem box36647_8_gram421_run16_eq : (box36647_8_gram421_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296)) = box36647_8_gram421_run16 := by decide +kernel

private theorem box36647_8_gram421_run : box36647_8_gram420_left.bind (run row36647Orientation.signs 24 0x42969264925495629542425121a94296a964925491549562a452429692544296925442969254429692a19154a9649564) = box36647_8_gram421_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x42969264925495629542425121a94296a964925491549562a452429692544296925442969254429692a19154a9649564 box36647_8_gram421_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x42969264925495629542425121a94296a964925491549562a452429692544296 box36647_8_gram421_run8_eq (box36647_8_gram421_run16_eq))

def box36647_8_gram421 : Tree 11 := .close 24 0x42969264925495629542425121a94296a964925491549562a452429692544296925442969254429692a19154a9649564
private theorem box36647_8_gram421_checked : box36647_8_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram420_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram421_run (by decide +kernel)

private def box36647_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram420_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_8_gram422_run0 : Option (Grid 11) := box36647_8_gram422_run0Rows.map Grid.ofRows
private theorem box36647_8_gram422_run0_eq : (box36647_8_gram420_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_8_gram422_run0 := by decide +kernel

private theorem box36647_8_gram422_run : box36647_8_gram420_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_8_gram422_run0 :=
  box36647_8_gram422_run0_eq

private def box36647_8_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram422_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram422_left : Option (Grid 11) := box36647_8_gram422_leftRows.map Grid.ofRows
private theorem box36647_8_gram422_left_eq : splitChild? row36647Orientation.signs box36647_8_gram422_run0 0 0 5 6 (172840822932959) false = box36647_8_gram422_left := by decide +kernel

private def box36647_8_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram422_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram422_right : Option (Grid 11) := box36647_8_gram422_rightRows.map Grid.ofRows
private theorem box36647_8_gram422_right_eq : splitChild? row36647Orientation.signs box36647_8_gram422_run0 0 0 5 6 (172840822932959) true = box36647_8_gram422_right := by decide +kernel

private def box36647_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram422_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265))).map Grid.toRows)
private def box36647_8_gram423_run0 : Option (Grid 11) := box36647_8_gram423_run0Rows.map Grid.ofRows
private theorem box36647_8_gram423_run0_eq : (box36647_8_gram422_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265)) = box36647_8_gram423_run0 := by decide +kernel

private theorem box36647_8_gram423_run : box36647_8_gram422_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a5a465a265) = box36647_8_gram423_run0 :=
  box36647_8_gram423_run0_eq

def box36647_8_gram423 : Tree 11 := .close 8 0x625454626542425142a621a5a465a265
private theorem box36647_8_gram423_checked : box36647_8_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram422_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram423_run (by decide +kernel)

private def box36647_8_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram422_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652))).map Grid.toRows)
private def box36647_8_gram424_run0 : Option (Grid 11) := box36647_8_gram424_run0Rows.map Grid.ofRows
private theorem box36647_8_gram424_run0_eq : (box36647_8_gram422_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652)) = box36647_8_gram424_run0 := by decide +kernel

private theorem box36647_8_gram424_run : box36647_8_gram422_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652) = box36647_8_gram424_run0 :=
  box36647_8_gram424_run0_eq

def box36647_8_gram424 : Tree 11 := .close 8 0x76424251427621a5a265769474627652
private theorem box36647_8_gram424_checked : box36647_8_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram422_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram424_run (by decide +kernel)

def box36647_8_gram422 : Tree 11 := .split 1 0x4296 5 6 (172840822932959) box36647_8_gram423 box36647_8_gram424
private theorem box36647_8_gram422_checked : box36647_8_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram420_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram422_run box36647_8_gram422_left_eq box36647_8_gram422_right_eq box36647_8_gram423_checked box36647_8_gram424_checked

def box36647_8_gram420 : Tree 11 := .split 1 0x4251 4 6 (-122349429750259) box36647_8_gram421 box36647_8_gram422
private theorem box36647_8_gram420_checked : box36647_8_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram412_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram420_run box36647_8_gram420_left_eq box36647_8_gram420_right_eq box36647_8_gram421_checked box36647_8_gram422_checked

def box36647_8_gram412 : Tree 11 := .split 9 0x215050626052506260529276a26550627652 4 5 (71858036567557) box36647_8_gram413 box36647_8_gram420
private theorem box36647_8_gram412_checked : box36647_8_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram402_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram412_run box36647_8_gram412_left_eq box36647_8_gram412_right_eq box36647_8_gram413_checked box36647_8_gram420_checked

def box36647_8_gram402 : Tree 11 := .split 0 0x0 5 6 (147595126341609) box36647_8_gram403 box36647_8_gram412
theorem box36647_8_gram402_checked : box36647_8_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram328_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram402_run box36647_8_gram402_left_eq box36647_8_gram402_right_eq box36647_8_gram403_checked box36647_8_gram412_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box08.Bounds

/-! # Gram checks for row 22007 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram4_right.bind (run row22007Orientation.signs 13 0x5021213032102130321021306320321065425432432121303210))).map Grid.toRows)
private def box22007_8_gram32_run0 : Option (Grid 12) := box22007_8_gram32_run0Rows.map Grid.ofRows
private theorem box22007_8_gram32_run0_eq : (box22007_8_gram4_right.bind (run row22007Orientation.signs 13 0x5021213032102130321021306320321065425432432121303210)) = box22007_8_gram32_run0 := by decide +kernel

private theorem box22007_8_gram32_run : box22007_8_gram4_right.bind (run row22007Orientation.signs 13 0x5021213032102130321021306320321065425432432121303210) = box22007_8_gram32_run0 :=
  box22007_8_gram32_run0_eq

private def box22007_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram32_run0 0 0 0 7 (175225453666542) false).map Grid.toRows)
private def box22007_8_gram32_left : Option (Grid 12) := box22007_8_gram32_leftRows.map Grid.ofRows
private theorem box22007_8_gram32_left_eq : splitChild? row22007Orientation.signs box22007_8_gram32_run0 0 0 0 7 (175225453666542) false = box22007_8_gram32_left := by decide +kernel

private def box22007_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram32_run0 0 0 0 7 (175225453666542) true).map Grid.toRows)
private def box22007_8_gram32_right : Option (Grid 12) := box22007_8_gram32_rightRows.map Grid.ofRows
private theorem box22007_8_gram32_right_eq : splitChild? row22007Orientation.signs box22007_8_gram32_run0 0 0 0 7 (175225453666542) true = box22007_8_gram32_right := by decide +kernel

private def box22007_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram32_left.bind (run row22007Orientation.signs 17 0x42767460405154214276746040515421427686727460827140515421607274207120))).map Grid.toRows)
private def box22007_8_gram33_run0 : Option (Grid 12) := box22007_8_gram33_run0Rows.map Grid.ofRows
private theorem box22007_8_gram33_run0_eq : (box22007_8_gram32_left.bind (run row22007Orientation.signs 17 0x42767460405154214276746040515421427686727460827140515421607274207120)) = box22007_8_gram33_run0 := by decide +kernel

private theorem box22007_8_gram33_run : box22007_8_gram32_left.bind (run row22007Orientation.signs 17 0x42767460405154214276746040515421427686727460827140515421607274207120) = box22007_8_gram33_run0 :=
  box22007_8_gram33_run0_eq

private def box22007_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram33_run0 0 0 0 7 (159281777349359) false).map Grid.toRows)
private def box22007_8_gram33_left : Option (Grid 12) := box22007_8_gram33_leftRows.map Grid.ofRows
private theorem box22007_8_gram33_left_eq : splitChild? row22007Orientation.signs box22007_8_gram33_run0 0 0 0 7 (159281777349359) false = box22007_8_gram33_left := by decide +kernel

private def box22007_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram33_run0 0 0 0 7 (159281777349359) true).map Grid.toRows)
private def box22007_8_gram33_right : Option (Grid 12) := box22007_8_gram33_rightRows.map Grid.ofRows
private theorem box22007_8_gram33_right_eq : splitChild? row22007Orientation.signs box22007_8_gram33_run0 0 0 0 7 (159281777349359) true = box22007_8_gram33_right := by decide +kernel

private def box22007_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram33_left.bind (run row22007Orientation.signs 9 0x304143214210427640766072405154217460))).map Grid.toRows)
private def box22007_8_gram34_run0 : Option (Grid 12) := box22007_8_gram34_run0Rows.map Grid.ofRows
private theorem box22007_8_gram34_run0_eq : (box22007_8_gram33_left.bind (run row22007Orientation.signs 9 0x304143214210427640766072405154217460)) = box22007_8_gram34_run0 := by decide +kernel

private theorem box22007_8_gram34_run : box22007_8_gram33_left.bind (run row22007Orientation.signs 9 0x304143214210427640766072405154217460) = box22007_8_gram34_run0 :=
  box22007_8_gram34_run0_eq

def box22007_8_gram34 : Tree 12 := .close 9 0x304143214210427640766072405154217460
private theorem box22007_8_gram34_checked : box22007_8_gram34.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram34_run (by decide +kernel)

private def box22007_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram33_right.bind (run row22007Orientation.signs 16 0x42767460405154214276a674a764904394607460405154214321427674606072))).map Grid.toRows)
private def box22007_8_gram35_run0 : Option (Grid 12) := box22007_8_gram35_run0Rows.map Grid.ofRows
private theorem box22007_8_gram35_run0_eq : (box22007_8_gram33_right.bind (run row22007Orientation.signs 16 0x42767460405154214276a674a764904394607460405154214321427674606072)) = box22007_8_gram35_run0 := by decide +kernel

private theorem box22007_8_gram35_run : box22007_8_gram33_right.bind (run row22007Orientation.signs 16 0x42767460405154214276a674a764904394607460405154214321427674606072) = box22007_8_gram35_run0 :=
  box22007_8_gram35_run0_eq

private def box22007_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram35_run0 0 0 1 2 (92887774244152) false).map Grid.toRows)
private def box22007_8_gram35_left : Option (Grid 12) := box22007_8_gram35_leftRows.map Grid.ofRows
private theorem box22007_8_gram35_left_eq : splitChild? row22007Orientation.signs box22007_8_gram35_run0 0 0 1 2 (92887774244152) false = box22007_8_gram35_left := by decide +kernel

private def box22007_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram35_run0 0 0 1 2 (92887774244152) true).map Grid.toRows)
private def box22007_8_gram35_right : Option (Grid 12) := box22007_8_gram35_rightRows.map Grid.ofRows
private theorem box22007_8_gram35_right_eq : splitChild? row22007Orientation.signs box22007_8_gram35_run0 0 0 1 2 (92887774244152) true = box22007_8_gram35_right := by decide +kernel

private def box22007_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram35_left.bind (run row22007Orientation.signs 32 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510a0864276a674a76491439043a04281328032867182714051542143219460746042606520a2877164904381328271405154215321432150219460712061203210))).map Grid.toRows)
private def box22007_8_gram36_run0 : Option (Grid 12) := box22007_8_gram36_run0Rows.map Grid.ofRows
private theorem box22007_8_gram36_run0_eq : (box22007_8_gram35_left.bind (run row22007Orientation.signs 32 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510a0864276a674a76491439043a04281328032867182714051542143219460746042606520a2877164904381328271405154215321432150219460712061203210)) = box22007_8_gram36_run0 := by decide +kernel

private def box22007_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram36_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510))).map Grid.toRows)
private def box22007_8_gram36_run32 : Option (Grid 12) := box22007_8_gram36_run32Rows.map Grid.ofRows
private theorem box22007_8_gram36_run32_eq : (box22007_8_gram36_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510)) = box22007_8_gram36_run32 := by decide +kernel

private def box22007_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram36_run32.bind (run row22007Orientation.signs 11 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5))).map Grid.toRows)
private def box22007_8_gram36_run64 : Option (Grid 12) := box22007_8_gram36_run64Rows.map Grid.ofRows
private theorem box22007_8_gram36_run64_eq : (box22007_8_gram36_run32.bind (run row22007Orientation.signs 11 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5)) = box22007_8_gram36_run64 := by decide +kernel

private theorem box22007_8_gram36_run : box22007_8_gram35_left.bind (run row22007Orientation.signs 75 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510a0864276a674a76491439043a04281328032867182714051542143219460746042606520a2877164904381328271405154215321432150219460712061203210) = box22007_8_gram36_run64 :=
  run_from_eq row22007Orientation.signs 32 43 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510a0864276a674a76491439043a04281328032867182714051542143219460746042606520a2877164904381328271405154215321432150219460712061203210 box22007_8_gram36_run0_eq (run_from_eq row22007Orientation.signs 32 11 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510 box22007_8_gram36_run32_eq (box22007_8_gram36_run64_eq))

def box22007_8_gram36 : Tree 12 := .close 75 0xa096a9b5a0656590a560a64095baa5b9a586a086a9b5a0659043867140518521542143219560a940a640a5409510a5b9a586a08642769143904385328132803286718271405154214321956094607460a940a6409510a0864276a674a76491439043a04281328032867182714051542143219460746042606520a2877164904381328271405154215321432150219460712061203210
private theorem box22007_8_gram36_checked : box22007_8_gram36.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram36_run (by decide +kernel)

private def box22007_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram35_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a08673858675853275328132827140518531823154217321532194604260a640654021303210a086a0648073904386714051542173214321502121307320712061203210))).map Grid.toRows)
private def box22007_8_gram37_run0 : Option (Grid 12) := box22007_8_gram37_run0Rows.map Grid.ofRows
private theorem box22007_8_gram37_run0_eq : (box22007_8_gram35_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a08673858675853275328132827140518531823154217321532194604260a640654021303210a086a0648073904386714051542173214321502121307320712061203210)) = box22007_8_gram37_run0 := by decide +kernel

private def box22007_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram37_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a0867385))).map Grid.toRows)
private def box22007_8_gram37_run32 : Option (Grid 12) := box22007_8_gram37_run32Rows.map Grid.ofRows
private theorem box22007_8_gram37_run32_eq : (box22007_8_gram37_run0.bind (run row22007Orientation.signs 24 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a0867385)) = box22007_8_gram37_run32 := by decide +kernel

private theorem box22007_8_gram37_run : box22007_8_gram35_right.bind (run row22007Orientation.signs 56 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a08673858675853275328132827140518531823154217321532194604260a640654021303210a086a0648073904386714051542173214321502121307320712061203210) = box22007_8_gram37_run32 :=
  run_from_eq row22007Orientation.signs 32 24 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a08673858675853275328132827140518531823154217321532194604260a640654021303210a086a0648073904386714051542173214321502121307320712061203210 box22007_8_gram37_run0_eq (box22007_8_gram37_run32_eq)

def box22007_8_gram37 : Tree 12 := .close 56 0xa5b9a586a9b5867595738532753282718521732153219760a940a640a540954065402130652071203210a586a08673858675853275328132827140518531823154217321532194604260a640654021303210a086a0648073904386714051542173214321502121307320712061203210
private theorem box22007_8_gram37_checked : box22007_8_gram37.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram37_run (by decide +kernel)

def box22007_8_gram35 : Tree 12 := .split 16 0x42767460405154214276a674a764904394607460405154214321427674606072 1 2 (92887774244152) box22007_8_gram36 box22007_8_gram37
private theorem box22007_8_gram35_checked : box22007_8_gram35.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram35_run box22007_8_gram35_left_eq box22007_8_gram35_right_eq box22007_8_gram36_checked box22007_8_gram37_checked

def box22007_8_gram33 : Tree 12 := .split 17 0x42767460405154214276746040515421427686727460827140515421607274207120 0 7 (159281777349359) box22007_8_gram34 box22007_8_gram35
private theorem box22007_8_gram33_checked : box22007_8_gram33.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram33_run box22007_8_gram33_left_eq box22007_8_gram33_right_eq box22007_8_gram34_checked box22007_8_gram35_checked

private def box22007_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram32_right.bind (run row22007Orientation.signs 3 0x863282717120))).map Grid.toRows)
private def box22007_8_gram38_run0 : Option (Grid 12) := box22007_8_gram38_run0Rows.map Grid.ofRows
private theorem box22007_8_gram38_run0_eq : (box22007_8_gram32_right.bind (run row22007Orientation.signs 3 0x863282717120)) = box22007_8_gram38_run0 := by decide +kernel

private theorem box22007_8_gram38_run : box22007_8_gram32_right.bind (run row22007Orientation.signs 3 0x863282717120) = box22007_8_gram38_run0 :=
  box22007_8_gram38_run0_eq

private def box22007_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram38_run0 0 0 0 7 (191169129983725) false).map Grid.toRows)
private def box22007_8_gram38_left : Option (Grid 12) := box22007_8_gram38_leftRows.map Grid.ofRows
private theorem box22007_8_gram38_left_eq : splitChild? row22007Orientation.signs box22007_8_gram38_run0 0 0 0 7 (191169129983725) false = box22007_8_gram38_left := by decide +kernel

private def box22007_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram38_run0 0 0 0 7 (191169129983725) true).map Grid.toRows)
private def box22007_8_gram38_right : Option (Grid 12) := box22007_8_gram38_rightRows.map Grid.ofRows
private theorem box22007_8_gram38_right_eq : splitChild? row22007Orientation.signs box22007_8_gram38_run0 0 0 0 7 (191169129983725) true = box22007_8_gram38_right := by decide +kernel

private def box22007_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram38_left.bind (run row22007Orientation.signs 7 0x4276746040515421607274207320))).map Grid.toRows)
private def box22007_8_gram39_run0 : Option (Grid 12) := box22007_8_gram39_run0Rows.map Grid.ofRows
private theorem box22007_8_gram39_run0_eq : (box22007_8_gram38_left.bind (run row22007Orientation.signs 7 0x4276746040515421607274207320)) = box22007_8_gram39_run0 := by decide +kernel

private theorem box22007_8_gram39_run : box22007_8_gram38_left.bind (run row22007Orientation.signs 7 0x4276746040515421607274207320) = box22007_8_gram39_run0 :=
  box22007_8_gram39_run0_eq

private def box22007_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram39_run0 0 0 1 2 (92887774244152) false).map Grid.toRows)
private def box22007_8_gram39_left : Option (Grid 12) := box22007_8_gram39_leftRows.map Grid.ofRows
private theorem box22007_8_gram39_left_eq : splitChild? row22007Orientation.signs box22007_8_gram39_run0 0 0 1 2 (92887774244152) false = box22007_8_gram39_left := by decide +kernel

private def box22007_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram39_run0 0 0 1 2 (92887774244152) true).map Grid.toRows)
private def box22007_8_gram39_right : Option (Grid 12) := box22007_8_gram39_rightRows.map Grid.ofRows
private theorem box22007_8_gram39_right_eq : splitChild? row22007Orientation.signs box22007_8_gram39_run0 0 0 1 2 (92887774244152) true = box22007_8_gram39_right := by decide +kernel

private def box22007_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram39_left.bind (run row22007Orientation.signs 32 0x4276a6849143904394607460843090438432405154214321946042769043946074604051542142768132803286718271746061728132827140515421532143215021712061203210))).map Grid.toRows)
private def box22007_8_gram40_run0 : Option (Grid 12) := box22007_8_gram40_run0Rows.map Grid.ofRows
private theorem box22007_8_gram40_run0_eq : (box22007_8_gram39_left.bind (run row22007Orientation.signs 32 0x4276a6849143904394607460843090438432405154214321946042769043946074604051542142768132803286718271746061728132827140515421532143215021712061203210)) = box22007_8_gram40_run0 := by decide +kernel

private def box22007_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram40_run0.bind (run row22007Orientation.signs 4 0x4276a68491439043))).map Grid.toRows)
private def box22007_8_gram40_run32 : Option (Grid 12) := box22007_8_gram40_run32Rows.map Grid.ofRows
private theorem box22007_8_gram40_run32_eq : (box22007_8_gram40_run0.bind (run row22007Orientation.signs 4 0x4276a68491439043)) = box22007_8_gram40_run32 := by decide +kernel

private theorem box22007_8_gram40_run : box22007_8_gram39_left.bind (run row22007Orientation.signs 36 0x4276a6849143904394607460843090438432405154214321946042769043946074604051542142768132803286718271746061728132827140515421532143215021712061203210) = box22007_8_gram40_run32 :=
  run_from_eq row22007Orientation.signs 32 4 0x4276a6849143904394607460843090438432405154214321946042769043946074604051542142768132803286718271746061728132827140515421532143215021712061203210 box22007_8_gram40_run0_eq (box22007_8_gram40_run32_eq)

private def box22007_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram40_run32 0 0 0 7 (183197291825133) false).map Grid.toRows)
private def box22007_8_gram40_left : Option (Grid 12) := box22007_8_gram40_leftRows.map Grid.ofRows
private theorem box22007_8_gram40_left_eq : splitChild? row22007Orientation.signs box22007_8_gram40_run32 0 0 0 7 (183197291825133) false = box22007_8_gram40_left := by decide +kernel

private def box22007_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram40_run32 0 0 0 7 (183197291825133) true).map Grid.toRows)
private def box22007_8_gram40_right : Option (Grid 12) := box22007_8_gram40_rightRows.map Grid.ofRows
private theorem box22007_8_gram40_right_eq : splitChild? row22007Orientation.signs box22007_8_gram40_run32 0 0 0 7 (183197291825133) true = box22007_8_gram40_right := by decide +kernel

private def box22007_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram40_left.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640a586a08642769043853286718271405154214321802194607460a64065206120a0864276a684a064849360728432813280329871867182719760946074607120))).map Grid.toRows)
private def box22007_8_gram41_run0 : Option (Grid 12) := box22007_8_gram41_run0Rows.map Grid.ofRows
private theorem box22007_8_gram41_run0_eq : (box22007_8_gram40_left.bind (run row22007Orientation.signs 32 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640a586a08642769043853286718271405154214321802194607460a64065206120a0864276a684a064849360728432813280329871867182719760946074607120)) = box22007_8_gram41_run0 := by decide +kernel

private def box22007_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram41_run0.bind (run row22007Orientation.signs 19 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640))).map Grid.toRows)
private def box22007_8_gram41_run32 : Option (Grid 12) := box22007_8_gram41_run32Rows.map Grid.ofRows
private theorem box22007_8_gram41_run32_eq : (box22007_8_gram41_run0.bind (run row22007Orientation.signs 19 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640)) = box22007_8_gram41_run32 := by decide +kernel

private theorem box22007_8_gram41_run : box22007_8_gram40_left.bind (run row22007Orientation.signs 51 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640a586a08642769043853286718271405154214321802194607460a64065206120a0864276a684a064849360728432813280329871867182719760946074607120) = box22007_8_gram41_run32 :=
  run_from_eq row22007Orientation.signs 32 19 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640a586a08642769043853286718271405154214321802194607460a64065206120a0864276a684a064849360728432813280329871867182719760946074607120 box22007_8_gram41_run0_eq (box22007_8_gram41_run32_eq)

def box22007_8_gram41 : Tree 12 := .close 51 0x40a9a096a9b5a06595609460a940a64095baa5b9a586a086a9b59043432195609460a940a640a586a08642769043853286718271405154214321802194607460a64065206120a0864276a684a064849360728432813280329871867182719760946074607120
private theorem box22007_8_gram41_checked : box22007_8_gram41.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram41_run (by decide +kernel)

private def box22007_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram40_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5a0658132a940a640a586a08690438532803286718271802195609460a64065206120a086a684a064904361726072843281328032867182714051542194607120))).map Grid.toRows)
private def box22007_8_gram42_run0 : Option (Grid 12) := box22007_8_gram42_run0Rows.map Grid.ofRows
private theorem box22007_8_gram42_run0_eq : (box22007_8_gram40_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5a0658132a940a640a586a08690438532803286718271802195609460a64065206120a086a684a064904361726072843281328032867182714051542194607120)) = box22007_8_gram42_run0 := by decide +kernel

private def box22007_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram42_run0.bind (run row22007Orientation.signs 14 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5))).map Grid.toRows)
private def box22007_8_gram42_run32 : Option (Grid 12) := box22007_8_gram42_run32Rows.map Grid.ofRows
private theorem box22007_8_gram42_run32_eq : (box22007_8_gram42_run0.bind (run row22007Orientation.signs 14 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5)) = box22007_8_gram42_run32 := by decide +kernel

private theorem box22007_8_gram42_run : box22007_8_gram40_right.bind (run row22007Orientation.signs 46 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5a0658132a940a640a586a08690438532803286718271802195609460a64065206120a086a684a064904361726072843281328032867182714051542194607120) = box22007_8_gram42_run32 :=
  run_from_eq row22007Orientation.signs 32 14 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5a0658132a940a640a586a08690438532803286718271802195609460a64065206120a086a684a064904361726072843281328032867182714051542194607120 box22007_8_gram42_run0_eq (box22007_8_gram42_run32_eq)

def box22007_8_gram42 : Tree 12 := .close 46 0xa5b9a586a9b58532867182719560a940a64095baa5b9a586a086a9b5a0658132a940a640a586a08690438532803286718271802195609460a64065206120a086a684a064904361726072843281328032867182714051542194607120
private theorem box22007_8_gram42_checked : box22007_8_gram42.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram42_run (by decide +kernel)

def box22007_8_gram40 : Tree 12 := .split 36 0x4276a6849143904394607460843090438432405154214321946042769043946074604051542142768132803286718271746061728132827140515421532143215021712061203210 0 7 (183197291825133) box22007_8_gram41 box22007_8_gram42
private theorem box22007_8_gram40_checked : box22007_8_gram40.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram40_run box22007_8_gram40_left_eq box22007_8_gram40_right_eq box22007_8_gram41_checked box22007_8_gram42_checked

private def box22007_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram39_right.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a6848493904361726532843281329871867182714051542153214321946074604260213071203210916390436372813282714051542173214321502194602130712061203210))).map Grid.toRows)
private def box22007_8_gram43_run0 : Option (Grid 12) := box22007_8_gram43_run0Rows.map Grid.ofRows
private theorem box22007_8_gram43_run0_eq : (box22007_8_gram39_right.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a6848493904361726532843281329871867182714051542153214321946074604260213071203210916390436372813282714051542173214321502194602130712061203210)) = box22007_8_gram43_run0 := by decide +kernel

private def box22007_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram43_run0.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a68484939043))).map Grid.toRows)
private def box22007_8_gram43_run32 : Option (Grid 12) := box22007_8_gram43_run32Rows.map Grid.ofRows
private theorem box22007_8_gram43_run32_eq : (box22007_8_gram43_run0.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a68484939043)) = box22007_8_gram43_run32 := by decide +kernel

private def box22007_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram43_run32.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265))).map Grid.toRows)
private def box22007_8_gram43_run64 : Option (Grid 12) := box22007_8_gram43_run64Rows.map Grid.ofRows
private theorem box22007_8_gram43_run64_eq : (box22007_8_gram43_run32.bind (run row22007Orientation.signs 32 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265)) = box22007_8_gram43_run64 := by decide +kernel

private def box22007_8_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram43_run64.bind (run row22007Orientation.signs 1 0x9430))).map Grid.toRows)
private def box22007_8_gram43_run96 : Option (Grid 12) := box22007_8_gram43_run96Rows.map Grid.ofRows
private theorem box22007_8_gram43_run96_eq : (box22007_8_gram43_run64.bind (run row22007Orientation.signs 1 0x9430)) = box22007_8_gram43_run96 := by decide +kernel

private theorem box22007_8_gram43_run : box22007_8_gram39_right.bind (run row22007Orientation.signs 97 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a6848493904361726532843281329871867182714051542153214321946074604260213071203210916390436372813282714051542173214321502194602130712061203210) = box22007_8_gram43_run96 :=
  run_from_eq row22007Orientation.signs 32 65 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a6848493904361726532843281329871867182714051542153214321946074604260213071203210916390436372813282714051542173214321502194602130712061203210 box22007_8_gram43_run0_eq (run_from_eq row22007Orientation.signs 32 33 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a68484939043 box22007_8_gram43_run32_eq (run_from_eq row22007Orientation.signs 32 1 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265 box22007_8_gram43_run64_eq (box22007_8_gram43_run96_eq)))

def box22007_8_gram43 : Tree 12 := .close 97 0x943090baa0b9a086b065a065b690a940b640a640a086a065b0549043b05265328671405154215321432180215021b490a5609460a640213065203210a0864276b265b065a684a06484939863904363726172b0526532843281328671827140515421732153214321802150219460746021306520712032104276b265a6848493904361726532843281329871867182714051542153214321946074604260213071203210916390436372813282714051542173214321502194602130712061203210
private theorem box22007_8_gram43_checked : box22007_8_gram43.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram43_run (by decide +kernel)

def box22007_8_gram39 : Tree 12 := .split 7 0x4276746040515421607274207320 1 2 (92887774244152) box22007_8_gram40 box22007_8_gram43
private theorem box22007_8_gram39_checked : box22007_8_gram39.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram39_run box22007_8_gram39_left_eq box22007_8_gram39_right_eq box22007_8_gram40_checked box22007_8_gram43_checked

private def box22007_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram38_right.bind (run row22007Orientation.signs 2 0x60727320))).map Grid.toRows)
private def box22007_8_gram44_run0 : Option (Grid 12) := box22007_8_gram44_run0Rows.map Grid.ofRows
private theorem box22007_8_gram44_run0_eq : (box22007_8_gram38_right.bind (run row22007Orientation.signs 2 0x60727320)) = box22007_8_gram44_run0 := by decide +kernel

private theorem box22007_8_gram44_run : box22007_8_gram38_right.bind (run row22007Orientation.signs 2 0x60727320) = box22007_8_gram44_run0 :=
  box22007_8_gram44_run0_eq

private def box22007_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram44_run0 0 0 1 2 (92887774244152) false).map Grid.toRows)
private def box22007_8_gram44_left : Option (Grid 12) := box22007_8_gram44_leftRows.map Grid.ofRows
private theorem box22007_8_gram44_left_eq : splitChild? row22007Orientation.signs box22007_8_gram44_run0 0 0 1 2 (92887774244152) false = box22007_8_gram44_left := by decide +kernel

private def box22007_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram44_run0 0 0 1 2 (92887774244152) true).map Grid.toRows)
private def box22007_8_gram44_right : Option (Grid 12) := box22007_8_gram44_rightRows.map Grid.ofRows
private theorem box22007_8_gram44_right_eq : splitChild? row22007Orientation.signs box22007_8_gram44_run0 0 0 1 2 (92887774244152) true = box22007_8_gram44_right := by decide +kernel

private def box22007_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram44_left.bind (run row22007Orientation.signs 24 0x405154764276a68490438432813286718271946074606520617275328132827174514051542153214321502171203210))).map Grid.toRows)
private def box22007_8_gram45_run0 : Option (Grid 12) := box22007_8_gram45_run0Rows.map Grid.ofRows
private theorem box22007_8_gram45_run0_eq : (box22007_8_gram44_left.bind (run row22007Orientation.signs 24 0x405154764276a68490438432813286718271946074606520617275328132827174514051542153214321502171203210)) = box22007_8_gram45_run0 := by decide +kernel

private theorem box22007_8_gram45_run : box22007_8_gram44_left.bind (run row22007Orientation.signs 24 0x405154764276a68490438432813286718271946074606520617275328132827174514051542153214321502171203210) = box22007_8_gram45_run0 :=
  box22007_8_gram45_run0_eq

private def box22007_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram45_run0 0 0 0 7 (199140968142316) false).map Grid.toRows)
private def box22007_8_gram45_left : Option (Grid 12) := box22007_8_gram45_leftRows.map Grid.ofRows
private theorem box22007_8_gram45_left_eq : splitChild? row22007Orientation.signs box22007_8_gram45_run0 0 0 0 7 (199140968142316) false = box22007_8_gram45_left := by decide +kernel

private def box22007_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram45_run0 0 0 0 7 (199140968142316) true).map Grid.toRows)
private def box22007_8_gram45_right : Option (Grid 12) := box22007_8_gram45_rightRows.map Grid.ofRows
private theorem box22007_8_gram45_right_eq : splitChild? row22007Orientation.signs box22007_8_gram45_run0 0 0 0 7 (199140968142316) true = box22007_8_gram45_right := by decide +kernel

private def box22007_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram45_left.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043853281328032867182714051542143218021946074604260a6406520a0864276a684a06490436172607284328132803286718271405154214321946074607120))).map Grid.toRows)
private def box22007_8_gram46_run0 : Option (Grid 12) := box22007_8_gram46_run0Rows.map Grid.ofRows
private theorem box22007_8_gram46_run0_eq : (box22007_8_gram45_left.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043853281328032867182714051542143218021946074604260a6406520a0864276a684a06490436172607284328132803286718271405154214321946074607120)) = box22007_8_gram46_run0 := by decide +kernel

private def box22007_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram46_run0.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043))).map Grid.toRows)
private def box22007_8_gram46_run32 : Option (Grid 12) := box22007_8_gram46_run32Rows.map Grid.ofRows
private theorem box22007_8_gram46_run32_eq : (box22007_8_gram46_run0.bind (run row22007Orientation.signs 32 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043)) = box22007_8_gram46_run32 := by decide +kernel

private def box22007_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram46_run32.bind (run row22007Orientation.signs 5 0x65a06590a64095baa5b9))).map Grid.toRows)
private def box22007_8_gram46_run64 : Option (Grid 12) := box22007_8_gram46_run64Rows.map Grid.ofRows
private theorem box22007_8_gram46_run64_eq : (box22007_8_gram46_run32.bind (run row22007Orientation.signs 5 0x65a06590a64095baa5b9)) = box22007_8_gram46_run64 := by decide +kernel

private theorem box22007_8_gram46_run : box22007_8_gram45_left.bind (run row22007Orientation.signs 69 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043853281328032867182714051542143218021946074604260a6406520a0864276a684a06490436172607284328132803286718271405154214321946074607120) = box22007_8_gram46_run64 :=
  run_from_eq row22007Orientation.signs 32 37 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043853281328032867182714051542143218021946074604260a6406520a0864276a684a06490436172607284328132803286718271405154214321946074607120 box22007_8_gram46_run0_eq (run_from_eq row22007Orientation.signs 32 5 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043 box22007_8_gram46_run32_eq (box22007_8_gram46_run64_eq))

def box22007_8_gram46 : Tree 12 := .close 69 0x65a06590a64095baa5b9a586a086a9b5a06590438032802195609460a940a64095ba85a6a586a086a9b5a065904385328671827140515421432195609460a940a640a586a08642769043853281328032867182714051542143218021946074604260a6406520a0864276a684a06490436172607284328132803286718271405154214321946074607120
private theorem box22007_8_gram46_checked : box22007_8_gram46.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram46_run (by decide +kernel)

private def box22007_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram45_right.bind (run row22007Orientation.signs 32 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460a640a586a08654764276b265a684a064904385328432813280328671827140515421432180219460746042606520547661726072753281328271745173207120))).map Grid.toRows)
private def box22007_8_gram47_run0 : Option (Grid 12) := box22007_8_gram47_run0Rows.map Grid.ofRows
private theorem box22007_8_gram47_run0_eq : (box22007_8_gram45_right.bind (run row22007Orientation.signs 32 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460a640a586a08654764276b265a684a064904385328432813280328671827140515421432180219460746042606520547661726072753281328271745173207120)) = box22007_8_gram47_run0 := by decide +kernel

private def box22007_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram47_run0.bind (run row22007Orientation.signs 28 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460))).map Grid.toRows)
private def box22007_8_gram47_run32 : Option (Grid 12) := box22007_8_gram47_run32Rows.map Grid.ofRows
private theorem box22007_8_gram47_run32_eq : (box22007_8_gram47_run0.bind (run row22007Orientation.signs 28 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460)) = box22007_8_gram47_run32 := by decide +kernel

private theorem box22007_8_gram47_run : box22007_8_gram45_right.bind (run row22007Orientation.signs 60 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460a640a586a08654764276b265a684a064904385328432813280328671827140515421432180219460746042606520547661726072753281328271745173207120) = box22007_8_gram47_run32 :=
  run_from_eq row22007Orientation.signs 32 28 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460a640a586a08654764276b265a684a064904385328432813280328671827140515421432180219460746042606520547661726072753281328271745173207120 box22007_8_gram47_run0_eq (box22007_8_gram47_run32_eq)

def box22007_8_gram47 : Tree 12 := .close 60 0xb4a0b490946090baa0b9a086b0659043803286718271b6909460a940b640a640a086b065a0659043b0528132803282714051542143219460a640a586a08654764276b265a684a064904385328432813280328671827140515421432180219460746042606520547661726072753281328271745173207120
private theorem box22007_8_gram47_checked : box22007_8_gram47.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram47_run (by decide +kernel)

def box22007_8_gram45 : Tree 12 := .split 24 0x405154764276a68490438432813286718271946074606520617275328132827174514051542153214321502171203210 0 7 (199140968142316) box22007_8_gram46 box22007_8_gram47
private theorem box22007_8_gram45_checked : box22007_8_gram45.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box22007_8_gram45_run box22007_8_gram45_left_eq box22007_8_gram45_right_eq box22007_8_gram46_checked box22007_8_gram47_checked

private def box22007_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram44_right.bind (run row22007Orientation.signs 32 0x90436172b352b0527532813282715021946021303210b265a684653284328132867182714051542173215321432121307120321042766372746021307420321040515421732150212130712061203210))).map Grid.toRows)
private def box22007_8_gram48_run0 : Option (Grid 12) := box22007_8_gram48_run0Rows.map Grid.ofRows
private theorem box22007_8_gram48_run0_eq : (box22007_8_gram44_right.bind (run row22007Orientation.signs 32 0x90436172b352b0527532813282715021946021303210b265a684653284328132867182714051542173215321432121307120321042766372746021307420321040515421732150212130712061203210)) = box22007_8_gram48_run0 := by decide +kernel

private def box22007_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram48_run0.bind (run row22007Orientation.signs 8 0x90436172b352b0527532813282715021))).map Grid.toRows)
private def box22007_8_gram48_run32 : Option (Grid 12) := box22007_8_gram48_run32Rows.map Grid.ofRows
private theorem box22007_8_gram48_run32_eq : (box22007_8_gram48_run0.bind (run row22007Orientation.signs 8 0x90436172b352b0527532813282715021)) = box22007_8_gram48_run32 := by decide +kernel

private theorem box22007_8_gram48_run : box22007_8_gram44_right.bind (run row22007Orientation.signs 40 0x90436172b352b0527532813282715021946021303210b265a684653284328132867182714051542173215321432121307120321042766372746021307420321040515421732150212130712061203210) = box22007_8_gram48_run32 :=
  run_from_eq row22007Orientation.signs 32 8 0x90436172b352b0527532813282715021946021303210b265a684653284328132867182714051542173215321432121307120321042766372746021307420321040515421732150212130712061203210 box22007_8_gram48_run0_eq (box22007_8_gram48_run32_eq)

private def box22007_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram48_run32 0 0 0 7 (199140968142316) false).map Grid.toRows)
private def box22007_8_gram48_left : Option (Grid 12) := box22007_8_gram48_leftRows.map Grid.ofRows
private theorem box22007_8_gram48_left_eq : splitChild? row22007Orientation.signs box22007_8_gram48_run32 0 0 0 7 (199140968142316) false = box22007_8_gram48_left := by decide +kernel

private def box22007_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_8_gram48_run32 0 0 0 7 (199140968142316) true).map Grid.toRows)
private def box22007_8_gram48_right : Option (Grid 12) := box22007_8_gram48_rightRows.map Grid.ofRows
private theorem box22007_8_gram48_right_eq : splitChild? row22007Orientation.signs box22007_8_gram48_run32 0 0 0 7 (199140968142316) true = box22007_8_gram48_right := by decide +kernel

private def box22007_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram48_left.bind (run row22007Orientation.signs 29 0xb4a0b4909460a086b065a06590434321b690a56094604260a6406520a086b065a684a064b6939043637260728432803286718271732194607120))).map Grid.toRows)
private def box22007_8_gram49_run0 : Option (Grid 12) := box22007_8_gram49_run0Rows.map Grid.ofRows
private theorem box22007_8_gram49_run0_eq : (box22007_8_gram48_left.bind (run row22007Orientation.signs 29 0xb4a0b4909460a086b065a06590434321b690a56094604260a6406520a086b065a684a064b6939043637260728432803286718271732194607120)) = box22007_8_gram49_run0 := by decide +kernel

private theorem box22007_8_gram49_run : box22007_8_gram48_left.bind (run row22007Orientation.signs 29 0xb4a0b4909460a086b065a06590434321b690a56094604260a6406520a086b065a684a064b6939043637260728432803286718271732194607120) = box22007_8_gram49_run0 :=
  box22007_8_gram49_run0_eq

def box22007_8_gram49 : Tree 12 := .close 29 0xb4a0b4909460a086b065a06590434321b690a56094604260a6406520a086b065a684a064b6939043637260728432803286718271732194607120
private theorem box22007_8_gram49_checked : box22007_8_gram49.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box22007_8_gram49_run (by decide +kernel)

private def box22007_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram48_right.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b065a065904365328032867182714051542143218021b69094604260b640a640a586a0864276b065a684a064904365726372617260728532753284328132803286718271745143218021946073207120))).map Grid.toRows)
private def box22007_8_gram50_run0 : Option (Grid 12) := box22007_8_gram50_run0Rows.map Grid.ofRows
private theorem box22007_8_gram50_run0_eq : (box22007_8_gram48_right.bind (run row22007Orientation.signs 32 0xb4a0b4909460a086b065a065904365328032867182714051542143218021b69094604260b640a640a586a0864276b065a684a064904365726372617260728532753284328132803286718271745143218021946073207120)) = box22007_8_gram50_run0 := by decide +kernel

private def box22007_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_8_gram50_run0.bind (run row22007Orientation.signs 12 0xb4a0b4909460a086b065a065904365328032867182714051))).map Grid.toRows)
private def box22007_8_gram50_run32 : Option (Grid 12) := box22007_8_gram50_run32Rows.map Grid.ofRows
private theorem box22007_8_gram50_run32_eq : (box22007_8_gram50_run0.bind (run row22007Orientation.signs 12 0xb4a0b4909460a086b065a065904365328032867182714051)) = box22007_8_gram50_run32 := by decide +kernel

private theorem box22007_8_gram50_run : box22007_8_gram48_right.bind (run row22007Orientation.signs 44 0xb4a0b4909460a086b065a065904365328032867182714051542143218021b69094604260b640a640a586a0864276b065a684a064904365726372617260728532753284328132803286718271745143218021946073207120) = box22007_8_gram50_run32 :=
  run_from_eq row22007Orientation.signs 32 12 0xb4a0b4909460a086b065a065904365328032867182714051542143218021b69094604260b640a640a586a0864276b065a684a064904365726372617260728532753284328132803286718271745143218021946073207120 box22007_8_gram50_run0_eq (box22007_8_gram50_run32_eq)

def box22007_8_gram50 : Tree 12 := .close 44 0xb4a0b4909460a086b065a065904365328032867182714051542143218021b69094604260b640a640a586a0864276b065a684a064904365726372617260728532753284328132803286718271745143218021946073207120
private theorem box22007_8_gram50_checked : box22007_8_gram50.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box22007_8_gram50_run (by decide +kernel)

def box22007_8_gram48 : Tree 12 := .split 40 0x90436172b352b0527532813282715021946021303210b265a684653284328132867182714051542173215321432121307120321042766372746021307420321040515421732150212130712061203210 0 7 (199140968142316) box22007_8_gram49 box22007_8_gram50
private theorem box22007_8_gram48_checked : box22007_8_gram48.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram48_run box22007_8_gram48_left_eq box22007_8_gram48_right_eq box22007_8_gram49_checked box22007_8_gram50_checked

def box22007_8_gram44 : Tree 12 := .split 2 0x60727320 1 2 (92887774244152) box22007_8_gram45 box22007_8_gram48
private theorem box22007_8_gram44_checked : box22007_8_gram44.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram44_run box22007_8_gram44_left_eq box22007_8_gram44_right_eq box22007_8_gram45_checked box22007_8_gram48_checked

def box22007_8_gram38 : Tree 12 := .split 3 0x863282717120 0 7 (191169129983725) box22007_8_gram39 box22007_8_gram44
private theorem box22007_8_gram38_checked : box22007_8_gram38.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram38_run box22007_8_gram38_left_eq box22007_8_gram38_right_eq box22007_8_gram39_checked box22007_8_gram44_checked

def box22007_8_gram32 : Tree 12 := .split 13 0x5021213032102130321021306320321065425432432121303210 0 7 (175225453666542) box22007_8_gram33 box22007_8_gram38
theorem box22007_8_gram32_checked : box22007_8_gram32.checkToFrom row22007Orientation.signs (fun _ => false) box22007_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_8_gram32_run box22007_8_gram32_left_eq box22007_8_gram32_right_eq box22007_8_gram33_checked box22007_8_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

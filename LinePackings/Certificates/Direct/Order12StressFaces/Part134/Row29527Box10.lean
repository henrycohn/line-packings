module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box29527_10_start : Option (Grid 12) := box29527_10_startRows.map Grid.ofRows
private theorem box29527_10_start_eq : (some (angleStart row29527Pattern row29527Cuts (208590549928640, 208959985835573))) = box29527_10_start := by decide +kernel

private def box29527_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310))).map Grid.toRows)
private def box29527_10_gram0_run0 : Option (Grid 12) := box29527_10_gram0_run0Rows.map Grid.ofRows
private theorem box29527_10_gram0_run0_eq : (box29527_10_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310)) = box29527_10_gram0_run0 := by decide +kernel

private theorem box29527_10_gram0_run : box29527_10_start.bind (run row29527Orientation.signs 6 0x63a4a043b092327073407310) = box29527_10_gram0_run0 :=
  box29527_10_gram0_run0_eq

private def box29527_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram0_run0 0 0 2 4 (-104868297531543) false).map Grid.toRows)
private def box29527_10_gram0_left : Option (Grid 12) := box29527_10_gram0_leftRows.map Grid.ofRows
private theorem box29527_10_gram0_left_eq : splitChild? row29527Orientation.signs box29527_10_gram0_run0 0 0 2 4 (-104868297531543) false = box29527_10_gram0_left := by decide +kernel

private def box29527_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram0_run0 0 0 2 4 (-104868297531543) true).map Grid.toRows)
private def box29527_10_gram0_right : Option (Grid 12) := box29527_10_gram0_rightRows.map Grid.ofRows
private theorem box29527_10_gram0_right_eq : splitChild? row29527Orientation.signs box29527_10_gram0_run0 0 0 2 4 (-104868297531543) true = box29527_10_gram0_right := by decide +kernel

private def box29527_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram0_left.bind (run row29527Orientation.signs 1 0x9432))).map Grid.toRows)
private def box29527_10_gram1_run0 : Option (Grid 12) := box29527_10_gram1_run0Rows.map Grid.ofRows
private theorem box29527_10_gram1_run0_eq : (box29527_10_gram0_left.bind (run row29527Orientation.signs 1 0x9432)) = box29527_10_gram1_run0 := by decide +kernel

private theorem box29527_10_gram1_run : box29527_10_gram0_left.bind (run row29527Orientation.signs 1 0x9432) = box29527_10_gram1_run0 :=
  box29527_10_gram1_run0_eq

private def box29527_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram1_run0 0 0 2 4 (-137121060720989) false).map Grid.toRows)
private def box29527_10_gram1_left : Option (Grid 12) := box29527_10_gram1_leftRows.map Grid.ofRows
private theorem box29527_10_gram1_left_eq : splitChild? row29527Orientation.signs box29527_10_gram1_run0 0 0 2 4 (-137121060720989) false = box29527_10_gram1_left := by decide +kernel

private def box29527_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram1_run0 0 0 2 4 (-137121060720989) true).map Grid.toRows)
private def box29527_10_gram1_right : Option (Grid 12) := box29527_10_gram1_rightRows.map Grid.ofRows
private theorem box29527_10_gram1_right_eq : splitChild? row29527Orientation.signs box29527_10_gram1_run0 0 0 2 4 (-137121060720989) true = box29527_10_gram1_right := by decide +kernel

private def box29527_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_10_gram2_run0 : Option (Grid 12) := box29527_10_gram2_run0Rows.map Grid.ofRows
private theorem box29527_10_gram2_run0_eq : (box29527_10_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_10_gram2_run0 := by decide +kernel

private theorem box29527_10_gram2_run : box29527_10_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_10_gram2_run0 :=
  box29527_10_gram2_run0_eq

def box29527_10_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_10_gram2_checked : box29527_10_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_10_gram2_run (by decide +kernel)

private def box29527_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram1_right.bind (run row29527Orientation.signs 1 0x84a6))).map Grid.toRows)
private def box29527_10_gram3_run0 : Option (Grid 12) := box29527_10_gram3_run0Rows.map Grid.ofRows
private theorem box29527_10_gram3_run0_eq : (box29527_10_gram1_right.bind (run row29527Orientation.signs 1 0x84a6)) = box29527_10_gram3_run0 := by decide +kernel

private theorem box29527_10_gram3_run : box29527_10_gram1_right.bind (run row29527Orientation.signs 1 0x84a6) = box29527_10_gram3_run0 :=
  box29527_10_gram3_run0_eq

private def box29527_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram3_run0 0 0 2 4 (-120994679126266) false).map Grid.toRows)
private def box29527_10_gram3_left : Option (Grid 12) := box29527_10_gram3_leftRows.map Grid.ofRows
private theorem box29527_10_gram3_left_eq : splitChild? row29527Orientation.signs box29527_10_gram3_run0 0 0 2 4 (-120994679126266) false = box29527_10_gram3_left := by decide +kernel

private def box29527_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram3_run0 0 0 2 4 (-120994679126266) true).map Grid.toRows)
private def box29527_10_gram3_right : Option (Grid 12) := box29527_10_gram3_rightRows.map Grid.ofRows
private theorem box29527_10_gram3_right_eq : splitChild? row29527Orientation.signs box29527_10_gram3_run0 0 0 2 4 (-120994679126266) true = box29527_10_gram3_right := by decide +kernel

private def box29527_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram3_left.bind (run row29527Orientation.signs 25 0xa26452635321b47084a65263a6539143b0715321327494735263b79173406340714070626342604264729432b42132402140))).map Grid.toRows)
private def box29527_10_gram4_run0 : Option (Grid 12) := box29527_10_gram4_run0Rows.map Grid.ofRows
private theorem box29527_10_gram4_run0_eq : (box29527_10_gram3_left.bind (run row29527Orientation.signs 25 0xa26452635321b47084a65263a6539143b0715321327494735263b79173406340714070626342604264729432b42132402140)) = box29527_10_gram4_run0 := by decide +kernel

private theorem box29527_10_gram4_run : box29527_10_gram3_left.bind (run row29527Orientation.signs 25 0xa26452635321b47084a65263a6539143b0715321327494735263b79173406340714070626342604264729432b42132402140) = box29527_10_gram4_run0 :=
  box29527_10_gram4_run0_eq

private def box29527_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram4_run0 0 0 2 4 (-129057869923628) false).map Grid.toRows)
private def box29527_10_gram4_left : Option (Grid 12) := box29527_10_gram4_leftRows.map Grid.ofRows
private theorem box29527_10_gram4_left_eq : splitChild? row29527Orientation.signs box29527_10_gram4_run0 0 0 2 4 (-129057869923628) false = box29527_10_gram4_left := by decide +kernel

private def box29527_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram4_run0 0 0 2 4 (-129057869923628) true).map Grid.toRows)
private def box29527_10_gram4_right : Option (Grid 12) := box29527_10_gram4_rightRows.map Grid.ofRows
private theorem box29527_10_gram4_right_eq : splitChild? row29527Orientation.signs box29527_10_gram4_run0 0 0 2 4 (-129057869923628) true = box29527_10_gram4_right := by decide +kernel

private def box29527_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram4_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_10_gram5_run0 : Option (Grid 12) := box29527_10_gram5_run0Rows.map Grid.ofRows
private theorem box29527_10_gram5_run0_eq : (box29527_10_gram4_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_10_gram5_run0 := by decide +kernel

private theorem box29527_10_gram5_run : box29527_10_gram4_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_10_gram5_run0 :=
  box29527_10_gram5_run0_eq

def box29527_10_gram5 : Tree 12 := .close 1 0x4120
private theorem box29527_10_gram5_checked : box29527_10_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box29527_10_gram5_run (by decide +kernel)

private def box29527_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram4_right.bind (run row29527Orientation.signs 32 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b2719271b721532163407140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a63274a364a2645263a6536472ba52864263425321))).map Grid.toRows)
private def box29527_10_gram6_run0 : Option (Grid 12) := box29527_10_gram6_run0Rows.map Grid.ofRows
private theorem box29527_10_gram6_run0_eq : (box29527_10_gram4_right.bind (run row29527Orientation.signs 32 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b2719271b721532163407140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a63274a364a2645263a6536472ba52864263425321)) = box29527_10_gram6_run0 := by decide +kernel

private def box29527_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram6_run0.bind (run row29527Orientation.signs 19 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b271))).map Grid.toRows)
private def box29527_10_gram6_run32 : Option (Grid 12) := box29527_10_gram6_run32Rows.map Grid.ofRows
private theorem box29527_10_gram6_run32_eq : (box29527_10_gram6_run0.bind (run row29527Orientation.signs 19 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b271)) = box29527_10_gram6_run32 := by decide +kernel

private theorem box29527_10_gram6_run : box29527_10_gram4_right.bind (run row29527Orientation.signs 51 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b2719271b721532163407140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a63274a364a2645263a6536472ba52864263425321) = box29527_10_gram6_run32 :=
  run_from_eq row29527Orientation.signs 32 19 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b2719271b721532163407140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a63274a364a2645263a6536472ba52864263425321 box29527_10_gram6_run0_eq (box29527_10_gram6_run32_eq)

def box29527_10_gram6 : Tree 12 := .close 51 0x914394b291b2b482947292b1b2a8ba87ba64a764a264a653b482b472a7428742b642b791b2719271b721532163407140b2a884a6a364a2645263a653b482b4727062ba5263426042b79153216340b2a884a63274a364a2645263a6536472ba52864263425321
private theorem box29527_10_gram6_checked : box29527_10_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box29527_10_gram6_run (by decide +kernel)

def box29527_10_gram4 : Tree 12 := .split 25 0xa26452635321b47084a65263a6539143b0715321327494735263b79173406340714070626342604264729432b42132402140 2 4 (-129057869923628) box29527_10_gram5 box29527_10_gram6
private theorem box29527_10_gram4_checked : box29527_10_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box29527_10_gram4_run box29527_10_gram4_left_eq box29527_10_gram4_right_eq box29527_10_gram5_checked box29527_10_gram6_checked

private def box29527_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram3_right.bind (run row29527Orientation.signs 32 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6a364a264a0645263a653b791b07153212140526391432143b79181703240327480649473874273406340714084a6706286426342604284a66472607286427042))).map Grid.toRows)
private def box29527_10_gram7_run0 : Option (Grid 12) := box29527_10_gram7_run0Rows.map Grid.ofRows
private theorem box29527_10_gram7_run0_eq : (box29527_10_gram3_right.bind (run row29527Orientation.signs 32 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6a364a264a0645263a653b791b07153212140526391432143b79181703240327480649473874273406340714084a6706286426342604284a66472607286427042)) = box29527_10_gram7_run0 := by decide +kernel

private def box29527_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram7_run0.bind (run row29527Orientation.signs 31 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6))).map Grid.toRows)
private def box29527_10_gram7_run32 : Option (Grid 12) := box29527_10_gram7_run32Rows.map Grid.ofRows
private theorem box29527_10_gram7_run32_eq : (box29527_10_gram7_run0.bind (run row29527Orientation.signs 31 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6)) = box29527_10_gram7_run32 := by decide +kernel

private theorem box29527_10_gram7_run : box29527_10_gram3_right.bind (run row29527Orientation.signs 63 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6a364a264a0645263a653b791b07153212140526391432143b79181703240327480649473874273406340714084a6706286426342604284a66472607286427042) = box29527_10_gram7_run32 :=
  run_from_eq row29527Orientation.signs 32 31 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6a364a264a0645263a653b791b07153212140526391432143b79181703240327480649473874273406340714084a6706286426342604284a66472607286427042 box29527_10_gram7_run0_eq (box29527_10_gram7_run32_eq)

def box29527_10_gram7 : Tree 12 := .close 63 0x312032b992b8b2a8ba87b3a5b2938742ba3287919871a740b2a881b784a6b3a5a364a264a653b392a082874298b1b2815321ba70a7408120b2a881b784a6a364a264a0645263a653b791b07153212140526391432143b79181703240327480649473874273406340714084a6706286426342604284a66472607286427042
private theorem box29527_10_gram7_checked : box29527_10_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_10_gram7_run (by decide +kernel)

def box29527_10_gram3 : Tree 12 := .split 1 0x84a6 2 4 (-120994679126266) box29527_10_gram4 box29527_10_gram7
private theorem box29527_10_gram3_checked : box29527_10_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_10_gram3_run box29527_10_gram3_left_eq box29527_10_gram3_right_eq box29527_10_gram4_checked box29527_10_gram7_checked

def box29527_10_gram1 : Tree 12 := .split 1 0x9432 2 4 (-137121060720989) box29527_10_gram2 box29527_10_gram3
private theorem box29527_10_gram1_checked : box29527_10_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_10_gram1_run box29527_10_gram1_left_eq box29527_10_gram1_right_eq box29527_10_gram2_checked box29527_10_gram3_checked

private theorem box29527_10_gram8_run : box29527_10_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_10_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_10_gram0_right

private def box29527_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram0_right 0 0 2 4 (-68276029836806) false).map Grid.toRows)
private def box29527_10_gram8_left : Option (Grid 12) := box29527_10_gram8_leftRows.map Grid.ofRows
private theorem box29527_10_gram8_left_eq : splitChild? row29527Orientation.signs box29527_10_gram0_right 0 0 2 4 (-68276029836806) false = box29527_10_gram8_left := by decide +kernel

private def box29527_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram0_right 0 0 2 4 (-68276029836806) true).map Grid.toRows)
private def box29527_10_gram8_right : Option (Grid 12) := box29527_10_gram8_rightRows.map Grid.ofRows
private theorem box29527_10_gram8_right_eq : splitChild? row29527Orientation.signs box29527_10_gram0_right 0 0 2 4 (-68276029836806) true = box29527_10_gram8_right := by decide +kernel

private def box29527_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram8_left.bind (run row29527Orientation.signs 10 0x84a63274b0717340714064727042b791b7212140))).map Grid.toRows)
private def box29527_10_gram9_run0 : Option (Grid 12) := box29527_10_gram9_run0Rows.map Grid.ofRows
private theorem box29527_10_gram9_run0_eq : (box29527_10_gram8_left.bind (run row29527Orientation.signs 10 0x84a63274b0717340714064727042b791b7212140)) = box29527_10_gram9_run0 := by decide +kernel

private theorem box29527_10_gram9_run : box29527_10_gram8_left.bind (run row29527Orientation.signs 10 0x84a63274b0717340714064727042b791b7212140) = box29527_10_gram9_run0 :=
  box29527_10_gram9_run0_eq

private def box29527_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram9_run0 0 0 2 4 (-86572163684175) false).map Grid.toRows)
private def box29527_10_gram9_left : Option (Grid 12) := box29527_10_gram9_leftRows.map Grid.ofRows
private theorem box29527_10_gram9_left_eq : splitChild? row29527Orientation.signs box29527_10_gram9_run0 0 0 2 4 (-86572163684175) false = box29527_10_gram9_left := by decide +kernel

private def box29527_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_10_gram9_run0 0 0 2 4 (-86572163684175) true).map Grid.toRows)
private def box29527_10_gram9_right : Option (Grid 12) := box29527_10_gram9_rightRows.map Grid.ofRows
private theorem box29527_10_gram9_right_eq : splitChild? row29527Orientation.signs box29527_10_gram9_run0 0 0 2 4 (-86572163684175) true = box29527_10_gram9_right := by decide +kernel

private def box29527_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram9_left.bind (run row29527Orientation.signs 32 0x42b9b4a884a6a6b5b684b284b491b490ba709470a740b4a884a6a0869143904386429432b071ba70a74032407140842084a6a0863274a064806494726472864270426042))).map Grid.toRows)
private def box29527_10_gram10_run0 : Option (Grid 12) := box29527_10_gram10_run0Rows.map Grid.ofRows
private theorem box29527_10_gram10_run0_eq : (box29527_10_gram9_left.bind (run row29527Orientation.signs 32 0x42b9b4a884a6a6b5b684b284b491b490ba709470a740b4a884a6a0869143904386429432b071ba70a74032407140842084a6a0863274a064806494726472864270426042)) = box29527_10_gram10_run0 := by decide +kernel

private def box29527_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram10_run0.bind (run row29527Orientation.signs 2 0x42b9b4a8))).map Grid.toRows)
private def box29527_10_gram10_run32 : Option (Grid 12) := box29527_10_gram10_run32Rows.map Grid.ofRows
private theorem box29527_10_gram10_run32_eq : (box29527_10_gram10_run0.bind (run row29527Orientation.signs 2 0x42b9b4a8)) = box29527_10_gram10_run32 := by decide +kernel

private theorem box29527_10_gram10_run : box29527_10_gram9_left.bind (run row29527Orientation.signs 34 0x42b9b4a884a6a6b5b684b284b491b490ba709470a740b4a884a6a0869143904386429432b071ba70a74032407140842084a6a0863274a064806494726472864270426042) = box29527_10_gram10_run32 :=
  run_from_eq row29527Orientation.signs 32 2 0x42b9b4a884a6a6b5b684b284b491b490ba709470a740b4a884a6a0869143904386429432b071ba70a74032407140842084a6a0863274a064806494726472864270426042 box29527_10_gram10_run0_eq (box29527_10_gram10_run32_eq)

def box29527_10_gram10 : Tree 12 := .close 34 0x42b9b4a884a6a6b5b684b284b491b490ba709470a740b4a884a6a0869143904386429432b071ba70a74032407140842084a6a0863274a064806494726472864270426042
private theorem box29527_10_gram10_checked : box29527_10_gram10.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box29527_10_gram10_run (by decide +kernel)

private def box29527_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240))).map Grid.toRows)
private def box29527_10_gram11_run0 : Option (Grid 12) := box29527_10_gram11_run0Rows.map Grid.ofRows
private theorem box29527_10_gram11_run0_eq : (box29527_10_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240)) = box29527_10_gram11_run0 := by decide +kernel

private theorem box29527_10_gram11_run : box29527_10_gram9_right.bind (run row29527Orientation.signs 3 0x214021303240) = box29527_10_gram11_run0 :=
  box29527_10_gram11_run0_eq

def box29527_10_gram11 : Tree 12 := .close 3 0x214021303240
private theorem box29527_10_gram11_checked : box29527_10_gram11.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box29527_10_gram11_run (by decide +kernel)

def box29527_10_gram9 : Tree 12 := .split 10 0x84a63274b0717340714064727042b791b7212140 2 4 (-86572163684175) box29527_10_gram10 box29527_10_gram11
private theorem box29527_10_gram9_checked : box29527_10_gram9.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box29527_10_gram9_run box29527_10_gram9_left_eq box29527_10_gram9_right_eq box29527_10_gram10_checked box29527_10_gram11_checked

private def box29527_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_10_gram8_right.bind (run row29527Orientation.signs 6 0x906490439472604294323240))).map Grid.toRows)
private def box29527_10_gram12_run0 : Option (Grid 12) := box29527_10_gram12_run0Rows.map Grid.ofRows
private theorem box29527_10_gram12_run0_eq : (box29527_10_gram8_right.bind (run row29527Orientation.signs 6 0x906490439472604294323240)) = box29527_10_gram12_run0 := by decide +kernel

private theorem box29527_10_gram12_run : box29527_10_gram8_right.bind (run row29527Orientation.signs 6 0x906490439472604294323240) = box29527_10_gram12_run0 :=
  box29527_10_gram12_run0_eq

def box29527_10_gram12 : Tree 12 := .close 6 0x906490439472604294323240
private theorem box29527_10_gram12_checked : box29527_10_gram12.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box29527_10_gram12_run (by decide +kernel)

def box29527_10_gram8 : Tree 12 := .split 0 0x0 2 4 (-68276029836806) box29527_10_gram9 box29527_10_gram12
private theorem box29527_10_gram8_checked : box29527_10_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_10_gram8_run box29527_10_gram8_left_eq box29527_10_gram8_right_eq box29527_10_gram9_checked box29527_10_gram12_checked

def box29527_10_gram0 : Tree 12 := .split 6 0x63a4a043b092327073407310 2 4 (-104868297531543) box29527_10_gram1 box29527_10_gram8
private theorem box29527_10_gram0_checked : box29527_10_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_10_start = true :=
  Tree.checkToFrom_split_eq box29527_10_gram0_run box29527_10_gram0_left_eq box29527_10_gram0_right_eq box29527_10_gram1_checked box29527_10_gram8_checked

def box29527_10 : CoherenceTree 12 := .box box29527_10_gram0

theorem box29527_10_checked : box29527_10.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box29527_10_gram0)
    box29527_10_start_eq box29527_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

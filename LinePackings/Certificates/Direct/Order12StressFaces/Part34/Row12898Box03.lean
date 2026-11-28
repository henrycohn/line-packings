module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12898_3_start : Option (Grid 12) := box12898_3_startRows.map Grid.ofRows
private theorem box12898_3_start_eq : (some (angleStart row12898Pattern row12898Cuts (204896190859312, 205265626766245))) = box12898_3_start := by decide +kernel

private def box12898_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_start.bind (run row12898Orientation.signs 9 0x61302130326060323260b295a263a9426032))).map Grid.toRows)
private def box12898_3_gram0_run0 : Option (Grid 12) := box12898_3_gram0_run0Rows.map Grid.ofRows
private theorem box12898_3_gram0_run0_eq : (box12898_3_start.bind (run row12898Orientation.signs 9 0x61302130326060323260b295a263a9426032)) = box12898_3_gram0_run0 := by decide +kernel

private theorem box12898_3_gram0_run : box12898_3_start.bind (run row12898Orientation.signs 9 0x61302130326060323260b295a263a9426032) = box12898_3_gram0_run0 :=
  box12898_3_gram0_run0_eq

private def box12898_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram0_run0 0 0 6 7 (111046945961443) false).map Grid.toRows)
private def box12898_3_gram0_left : Option (Grid 12) := box12898_3_gram0_leftRows.map Grid.ofRows
private theorem box12898_3_gram0_left_eq : splitChild? row12898Orientation.signs box12898_3_gram0_run0 0 0 6 7 (111046945961443) false = box12898_3_gram0_left := by decide +kernel

private def box12898_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram0_run0 0 0 6 7 (111046945961443) true).map Grid.toRows)
private def box12898_3_gram0_right : Option (Grid 12) := box12898_3_gram0_rightRows.map Grid.ofRows
private theorem box12898_3_gram0_right_eq : splitChild? row12898Orientation.signs box12898_3_gram0_run0 0 0 6 7 (111046945961443) true = box12898_3_gram0_right := by decide +kernel

private theorem box12898_3_gram1_run : box12898_3_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_3_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_3_gram0_left

private def box12898_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram0_left 0 0 7 8 (125594669918335) false).map Grid.toRows)
private def box12898_3_gram1_left : Option (Grid 12) := box12898_3_gram1_leftRows.map Grid.ofRows
private theorem box12898_3_gram1_left_eq : splitChild? row12898Orientation.signs box12898_3_gram0_left 0 0 7 8 (125594669918335) false = box12898_3_gram1_left := by decide +kernel

private def box12898_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram0_left 0 0 7 8 (125594669918335) true).map Grid.toRows)
private def box12898_3_gram1_right : Option (Grid 12) := box12898_3_gram1_rightRows.map Grid.ofRows
private theorem box12898_3_gram1_right_eq : splitChild? row12898Orientation.signs box12898_3_gram0_left 0 0 7 8 (125594669918335) true = box12898_3_gram1_right := by decide +kernel

private def box12898_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173))).map Grid.toRows)
private def box12898_3_gram2_run0 : Option (Grid 12) := box12898_3_gram2_run0Rows.map Grid.ofRows
private theorem box12898_3_gram2_run0_eq : (box12898_3_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173)) = box12898_3_gram2_run0 := by decide +kernel

private theorem box12898_3_gram2_run : box12898_3_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173) = box12898_3_gram2_run0 :=
  box12898_3_gram2_run0_eq

private def box12898_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram2_run0 0 0 6 7 (63937605559042) false).map Grid.toRows)
private def box12898_3_gram2_left : Option (Grid 12) := box12898_3_gram2_leftRows.map Grid.ofRows
private theorem box12898_3_gram2_left_eq : splitChild? row12898Orientation.signs box12898_3_gram2_run0 0 0 6 7 (63937605559042) false = box12898_3_gram2_left := by decide +kernel

private def box12898_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram2_run0 0 0 6 7 (63937605559042) true).map Grid.toRows)
private def box12898_3_gram2_right : Option (Grid 12) := box12898_3_gram2_rightRows.map Grid.ofRows
private theorem box12898_3_gram2_right_eq : splitChild? row12898Orientation.signs box12898_3_gram2_run0 0 0 6 7 (63937605559042) true = box12898_3_gram2_right := by decide +kernel

private theorem box12898_3_gram3_run : box12898_3_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_3_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_3_gram2_left

private def box12898_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram2_left 0 0 7 8 (88238675022068) false).map Grid.toRows)
private def box12898_3_gram3_left : Option (Grid 12) := box12898_3_gram3_leftRows.map Grid.ofRows
private theorem box12898_3_gram3_left_eq : splitChild? row12898Orientation.signs box12898_3_gram2_left 0 0 7 8 (88238675022068) false = box12898_3_gram3_left := by decide +kernel

private def box12898_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram2_left 0 0 7 8 (88238675022068) true).map Grid.toRows)
private def box12898_3_gram3_right : Option (Grid 12) := box12898_3_gram3_rightRows.map Grid.ofRows
private theorem box12898_3_gram3_right_eq : splitChild? row12898Orientation.signs box12898_3_gram2_left 0 0 7 8 (88238675022068) true = box12898_3_gram3_right := by decide +kernel

private def box12898_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box12898_3_gram4_run0 : Option (Grid 12) := box12898_3_gram4_run0Rows.map Grid.ofRows
private theorem box12898_3_gram4_run0_eq : (box12898_3_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7)) = box12898_3_gram4_run0 := by decide +kernel

private theorem box12898_3_gram4_run : box12898_3_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7) = box12898_3_gram4_run0 :=
  box12898_3_gram4_run0_eq

def box12898_3_gram4 : Tree 12 := .close 2 0x71a881a7
private theorem box12898_3_gram4_checked : box12898_3_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram4_run (by decide +kernel)

private def box12898_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_3_gram5_run0 : Option (Grid 12) := box12898_3_gram5_run0Rows.map Grid.ofRows
private theorem box12898_3_gram5_run0_eq : (box12898_3_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_3_gram5_run0 := by decide +kernel

private theorem box12898_3_gram5_run : box12898_3_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_3_gram5_run0 :=
  box12898_3_gram5_run0_eq

private def box12898_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram5_run0 0 0 6 7 (40382935357842) false).map Grid.toRows)
private def box12898_3_gram5_left : Option (Grid 12) := box12898_3_gram5_leftRows.map Grid.ofRows
private theorem box12898_3_gram5_left_eq : splitChild? row12898Orientation.signs box12898_3_gram5_run0 0 0 6 7 (40382935357842) false = box12898_3_gram5_left := by decide +kernel

private def box12898_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram5_run0 0 0 6 7 (40382935357842) true).map Grid.toRows)
private def box12898_3_gram5_right : Option (Grid 12) := box12898_3_gram5_rightRows.map Grid.ofRows
private theorem box12898_3_gram5_right_eq : splitChild? row12898Orientation.signs box12898_3_gram5_run0 0 0 6 7 (40382935357842) true = box12898_3_gram5_right := by decide +kernel

private def box12898_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram5_left.bind (run row12898Orientation.signs 7 0x72633260608797a6b67360737063))).map Grid.toRows)
private def box12898_3_gram6_run0 : Option (Grid 12) := box12898_3_gram6_run0Rows.map Grid.ofRows
private theorem box12898_3_gram6_run0_eq : (box12898_3_gram5_left.bind (run row12898Orientation.signs 7 0x72633260608797a6b67360737063)) = box12898_3_gram6_run0 := by decide +kernel

private theorem box12898_3_gram6_run : box12898_3_gram5_left.bind (run row12898Orientation.signs 7 0x72633260608797a6b67360737063) = box12898_3_gram6_run0 :=
  box12898_3_gram6_run0_eq

private def box12898_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram6_run0 0 0 7 8 (106916672470201) false).map Grid.toRows)
private def box12898_3_gram6_left : Option (Grid 12) := box12898_3_gram6_leftRows.map Grid.ofRows
private theorem box12898_3_gram6_left_eq : splitChild? row12898Orientation.signs box12898_3_gram6_run0 0 0 7 8 (106916672470201) false = box12898_3_gram6_left := by decide +kernel

private def box12898_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram6_run0 0 0 7 8 (106916672470201) true).map Grid.toRows)
private def box12898_3_gram6_right : Option (Grid 12) := box12898_3_gram6_rightRows.map Grid.ofRows
private theorem box12898_3_gram6_right_eq : splitChild? row12898Orientation.signs box12898_3_gram6_run0 0 0 7 8 (106916672470201) true = box12898_3_gram6_right := by decide +kernel

private def box12898_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram6_left.bind (run row12898Orientation.signs 18 0x321032b821b782767295b18372633260723075b963b881a7b687b3876087978697837083))).map Grid.toRows)
private def box12898_3_gram7_run0 : Option (Grid 12) := box12898_3_gram7_run0Rows.map Grid.ofRows
private theorem box12898_3_gram7_run0_eq : (box12898_3_gram6_left.bind (run row12898Orientation.signs 18 0x321032b821b782767295b18372633260723075b963b881a7b687b3876087978697837083)) = box12898_3_gram7_run0 := by decide +kernel

private theorem box12898_3_gram7_run : box12898_3_gram6_left.bind (run row12898Orientation.signs 18 0x321032b821b782767295b18372633260723075b963b881a7b687b3876087978697837083) = box12898_3_gram7_run0 :=
  box12898_3_gram7_run0_eq

def box12898_3_gram7 : Tree 12 := .close 18 0x321032b821b782767295b18372633260723075b963b881a7b687b3876087978697837083
private theorem box12898_3_gram7_checked : box12898_3_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram7_run (by decide +kernel)

private def box12898_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram6_right.bind (run row12898Orientation.signs 18 0x321021b932767295b1837263b16361727230213075b932b963b893b7b687b38797869783))).map Grid.toRows)
private def box12898_3_gram8_run0 : Option (Grid 12) := box12898_3_gram8_run0Rows.map Grid.ofRows
private theorem box12898_3_gram8_run0_eq : (box12898_3_gram6_right.bind (run row12898Orientation.signs 18 0x321021b932767295b1837263b16361727230213075b932b963b893b7b687b38797869783)) = box12898_3_gram8_run0 := by decide +kernel

private theorem box12898_3_gram8_run : box12898_3_gram6_right.bind (run row12898Orientation.signs 18 0x321021b932767295b1837263b16361727230213075b932b963b893b7b687b38797869783) = box12898_3_gram8_run0 :=
  box12898_3_gram8_run0_eq

def box12898_3_gram8 : Tree 12 := .close 18 0x321021b932767295b1837263b16361727230213075b932b963b893b7b687b38797869783
private theorem box12898_3_gram8_checked : box12898_3_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram8_run (by decide +kernel)

def box12898_3_gram6 : Tree 12 := .split 7 0x72633260608797a6b67360737063 7 8 (106916672470201) box12898_3_gram7 box12898_3_gram8
private theorem box12898_3_gram6_checked : box12898_3_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram6_run box12898_3_gram6_left_eq box12898_3_gram6_right_eq box12898_3_gram7_checked box12898_3_gram8_checked

private def box12898_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram5_right.bind (run row12898Orientation.signs 2 0xa376a076))).map Grid.toRows)
private def box12898_3_gram9_run0 : Option (Grid 12) := box12898_3_gram9_run0Rows.map Grid.ofRows
private theorem box12898_3_gram9_run0_eq : (box12898_3_gram5_right.bind (run row12898Orientation.signs 2 0xa376a076)) = box12898_3_gram9_run0 := by decide +kernel

private theorem box12898_3_gram9_run : box12898_3_gram5_right.bind (run row12898Orientation.signs 2 0xa376a076) = box12898_3_gram9_run0 :=
  box12898_3_gram9_run0_eq

private def box12898_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram9_run0 0 0 7 8 (106916672470201) false).map Grid.toRows)
private def box12898_3_gram9_left : Option (Grid 12) := box12898_3_gram9_leftRows.map Grid.ofRows
private theorem box12898_3_gram9_left_eq : splitChild? row12898Orientation.signs box12898_3_gram9_run0 0 0 7 8 (106916672470201) false = box12898_3_gram9_left := by decide +kernel

private def box12898_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram9_run0 0 0 7 8 (106916672470201) true).map Grid.toRows)
private def box12898_3_gram9_right : Option (Grid 12) := box12898_3_gram9_rightRows.map Grid.ofRows
private theorem box12898_3_gram9_right_eq : splitChild? row12898Orientation.signs box12898_3_gram9_run0 0 0 7 8 (106916672470201) true = box12898_3_gram9_right := by decide +kernel

private def box12898_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876))).map Grid.toRows)
private def box12898_3_gram10_run0 : Option (Grid 12) := box12898_3_gram10_run0Rows.map Grid.ofRows
private theorem box12898_3_gram10_run0_eq : (box12898_3_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876)) = box12898_3_gram10_run0 := by decide +kernel

private theorem box12898_3_gram10_run : box12898_3_gram9_left.bind (run row12898Orientation.signs 4 0xa83181a7a387a876) = box12898_3_gram10_run0 :=
  box12898_3_gram10_run0_eq

def box12898_3_gram10 : Tree 12 := .close 4 0xa83181a7a387a876
private theorem box12898_3_gram10_checked : box12898_3_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram10_run (by decide +kernel)

private def box12898_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram9_right.bind (run row12898Orientation.signs 32 0x312032b993b7b297938797a692a6a9869786217661a3a9839783a263726393b2a871a230321072b921b971a86198b18781a39783b1837263a03193b8b387a387638797a6a942))).map Grid.toRows)
private def box12898_3_gram11_run0 : Option (Grid 12) := box12898_3_gram11_run0Rows.map Grid.ofRows
private theorem box12898_3_gram11_run0_eq : (box12898_3_gram9_right.bind (run row12898Orientation.signs 32 0x312032b993b7b297938797a692a6a9869786217661a3a9839783a263726393b2a871a230321072b921b971a86198b18781a39783b1837263a03193b8b387a387638797a6a942)) = box12898_3_gram11_run0 := by decide +kernel

private def box12898_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram11_run0.bind (run row12898Orientation.signs 3 0x312032b993b7))).map Grid.toRows)
private def box12898_3_gram11_run32 : Option (Grid 12) := box12898_3_gram11_run32Rows.map Grid.ofRows
private theorem box12898_3_gram11_run32_eq : (box12898_3_gram11_run0.bind (run row12898Orientation.signs 3 0x312032b993b7)) = box12898_3_gram11_run32 := by decide +kernel

private theorem box12898_3_gram11_run : box12898_3_gram9_right.bind (run row12898Orientation.signs 35 0x312032b993b7b297938797a692a6a9869786217661a3a9839783a263726393b2a871a230321072b921b971a86198b18781a39783b1837263a03193b8b387a387638797a6a942) = box12898_3_gram11_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x312032b993b7b297938797a692a6a9869786217661a3a9839783a263726393b2a871a230321072b921b971a86198b18781a39783b1837263a03193b8b387a387638797a6a942 box12898_3_gram11_run0_eq (box12898_3_gram11_run32_eq)

def box12898_3_gram11 : Tree 12 := .close 35 0x312032b993b7b297938797a692a6a9869786217661a3a9839783a263726393b2a871a230321072b921b971a86198b18781a39783b1837263a03193b8b387a387638797a6a942
private theorem box12898_3_gram11_checked : box12898_3_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram11_run (by decide +kernel)

def box12898_3_gram9 : Tree 12 := .split 2 0xa376a076 7 8 (106916672470201) box12898_3_gram10 box12898_3_gram11
private theorem box12898_3_gram9_checked : box12898_3_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram9_run box12898_3_gram9_left_eq box12898_3_gram9_right_eq box12898_3_gram10_checked box12898_3_gram11_checked

def box12898_3_gram5 : Tree 12 := .split 1 0xb387 6 7 (40382935357842) box12898_3_gram6 box12898_3_gram9
private theorem box12898_3_gram5_checked : box12898_3_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram5_run box12898_3_gram5_left_eq box12898_3_gram5_right_eq box12898_3_gram6_checked box12898_3_gram9_checked

def box12898_3_gram3 : Tree 12 := .split 0 0x0 7 8 (88238675022068) box12898_3_gram4 box12898_3_gram5
private theorem box12898_3_gram3_checked : box12898_3_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram3_run box12898_3_gram3_left_eq box12898_3_gram3_right_eq box12898_3_gram4_checked box12898_3_gram5_checked

private def box12898_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram2_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_3_gram12_run0 : Option (Grid 12) := box12898_3_gram12_run0Rows.map Grid.ofRows
private theorem box12898_3_gram12_run0_eq : (box12898_3_gram2_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_3_gram12_run0 := by decide +kernel

private theorem box12898_3_gram12_run : box12898_3_gram2_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_3_gram12_run0 :=
  box12898_3_gram12_run0_eq

private def box12898_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram12_run0 0 0 7 8 (88238675022068) false).map Grid.toRows)
private def box12898_3_gram12_left : Option (Grid 12) := box12898_3_gram12_leftRows.map Grid.ofRows
private theorem box12898_3_gram12_left_eq : splitChild? row12898Orientation.signs box12898_3_gram12_run0 0 0 7 8 (88238675022068) false = box12898_3_gram12_left := by decide +kernel

private def box12898_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram12_run0 0 0 7 8 (88238675022068) true).map Grid.toRows)
private def box12898_3_gram12_right : Option (Grid 12) := box12898_3_gram12_rightRows.map Grid.ofRows
private theorem box12898_3_gram12_right_eq : splitChild? row12898Orientation.signs box12898_3_gram12_run0 0 0 7 8 (88238675022068) true = box12898_3_gram12_right := by decide +kernel

private def box12898_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram12_left.bind (run row12898Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box12898_3_gram13_run0 : Option (Grid 12) := box12898_3_gram13_run0Rows.map Grid.ofRows
private theorem box12898_3_gram13_run0_eq : (box12898_3_gram12_left.bind (run row12898Orientation.signs 2 0x71a881a7)) = box12898_3_gram13_run0 := by decide +kernel

private theorem box12898_3_gram13_run : box12898_3_gram12_left.bind (run row12898Orientation.signs 2 0x71a881a7) = box12898_3_gram13_run0 :=
  box12898_3_gram13_run0_eq

def box12898_3_gram13 : Tree 12 := .close 2 0x71a881a7
private theorem box12898_3_gram13_checked : box12898_3_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram13_run (by decide +kernel)

private def box12898_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram12_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783))).map Grid.toRows)
private def box12898_3_gram14_run0 : Option (Grid 12) := box12898_3_gram14_run0Rows.map Grid.ofRows
private theorem box12898_3_gram14_run0_eq : (box12898_3_gram12_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783)) = box12898_3_gram14_run0 := by decide +kernel

private theorem box12898_3_gram14_run : box12898_3_gram12_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783) = box12898_3_gram14_run0 :=
  box12898_3_gram14_run0_eq

private def box12898_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram14_run0 0 0 6 7 (87492275760242) false).map Grid.toRows)
private def box12898_3_gram14_left : Option (Grid 12) := box12898_3_gram14_leftRows.map Grid.ofRows
private theorem box12898_3_gram14_left_eq : splitChild? row12898Orientation.signs box12898_3_gram14_run0 0 0 6 7 (87492275760242) false = box12898_3_gram14_left := by decide +kernel

private def box12898_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram14_run0 0 0 6 7 (87492275760242) true).map Grid.toRows)
private def box12898_3_gram14_right : Option (Grid 12) := box12898_3_gram14_rightRows.map Grid.ofRows
private theorem box12898_3_gram14_right_eq : splitChild? row12898Orientation.signs box12898_3_gram14_run0 0 0 6 7 (87492275760242) true = box12898_3_gram14_right := by decide +kernel

private def box12898_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram14_left.bind (run row12898Orientation.signs 15 0x326121306120321021766031613061a7603171a8619881a372b997a6a376))).map Grid.toRows)
private def box12898_3_gram15_run0 : Option (Grid 12) := box12898_3_gram15_run0Rows.map Grid.ofRows
private theorem box12898_3_gram15_run0_eq : (box12898_3_gram14_left.bind (run row12898Orientation.signs 15 0x326121306120321021766031613061a7603171a8619881a372b997a6a376)) = box12898_3_gram15_run0 := by decide +kernel

private theorem box12898_3_gram15_run : box12898_3_gram14_left.bind (run row12898Orientation.signs 15 0x326121306120321021766031613061a7603171a8619881a372b997a6a376) = box12898_3_gram15_run0 :=
  box12898_3_gram15_run0_eq

def box12898_3_gram15 : Tree 12 := .close 15 0x326121306120321021766031613061a7603171a8619881a372b997a6a376
private theorem box12898_3_gram15_checked : box12898_3_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram15_run (by decide +kernel)

private def box12898_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram14_right.bind (run row12898Orientation.signs 12 0x70627261603172b961a797a676a171a8619881a3a3766173))).map Grid.toRows)
private def box12898_3_gram16_run0 : Option (Grid 12) := box12898_3_gram16_run0Rows.map Grid.ofRows
private theorem box12898_3_gram16_run0_eq : (box12898_3_gram14_right.bind (run row12898Orientation.signs 12 0x70627261603172b961a797a676a171a8619881a3a3766173)) = box12898_3_gram16_run0 := by decide +kernel

private theorem box12898_3_gram16_run : box12898_3_gram14_right.bind (run row12898Orientation.signs 12 0x70627261603172b961a797a676a171a8619881a3a3766173) = box12898_3_gram16_run0 :=
  box12898_3_gram16_run0_eq

def box12898_3_gram16 : Tree 12 := .close 12 0x70627261603172b961a797a676a171a8619881a3a3766173
private theorem box12898_3_gram16_checked : box12898_3_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram16_run (by decide +kernel)

def box12898_3_gram14 : Tree 12 := .split 4 0x91b2b183b3879783 6 7 (87492275760242) box12898_3_gram15 box12898_3_gram16
private theorem box12898_3_gram14_checked : box12898_3_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram14_run box12898_3_gram14_left_eq box12898_3_gram14_right_eq box12898_3_gram15_checked box12898_3_gram16_checked

def box12898_3_gram12 : Tree 12 := .split 1 0x7263 7 8 (88238675022068) box12898_3_gram13 box12898_3_gram14
private theorem box12898_3_gram12_checked : box12898_3_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram12_run box12898_3_gram12_left_eq box12898_3_gram12_right_eq box12898_3_gram13_checked box12898_3_gram14_checked

def box12898_3_gram2 : Tree 12 := .split 3 0x87a170838173 6 7 (63937605559042) box12898_3_gram3 box12898_3_gram12
private theorem box12898_3_gram2_checked : box12898_3_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram2_run box12898_3_gram2_left_eq box12898_3_gram2_right_eq box12898_3_gram3_checked box12898_3_gram12_checked

private theorem box12898_3_gram17_run : box12898_3_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_3_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_3_gram1_right

private def box12898_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram1_right 0 0 6 7 (63937605559042) false).map Grid.toRows)
private def box12898_3_gram17_left : Option (Grid 12) := box12898_3_gram17_leftRows.map Grid.ofRows
private theorem box12898_3_gram17_left_eq : splitChild? row12898Orientation.signs box12898_3_gram1_right 0 0 6 7 (63937605559042) false = box12898_3_gram17_left := by decide +kernel

private def box12898_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram1_right 0 0 6 7 (63937605559042) true).map Grid.toRows)
private def box12898_3_gram17_right : Option (Grid 12) := box12898_3_gram17_rightRows.map Grid.ofRows
private theorem box12898_3_gram17_right_eq : splitChild? row12898Orientation.signs box12898_3_gram1_right 0 0 6 7 (63937605559042) true = box12898_3_gram17_right := by decide +kernel

private theorem box12898_3_gram18_run : box12898_3_gram17_left.bind (run row12898Orientation.signs 0 0x0) = box12898_3_gram17_left :=
  run_from_zero row12898Orientation.signs 0 box12898_3_gram17_left

private def box12898_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram17_left 0 0 7 8 (165430148342290) false).map Grid.toRows)
private def box12898_3_gram18_left : Option (Grid 12) := box12898_3_gram18_leftRows.map Grid.ofRows
private theorem box12898_3_gram18_left_eq : splitChild? row12898Orientation.signs box12898_3_gram17_left 0 0 7 8 (165430148342290) false = box12898_3_gram18_left := by decide +kernel

private def box12898_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram17_left 0 0 7 8 (165430148342290) true).map Grid.toRows)
private def box12898_3_gram18_right : Option (Grid 12) := box12898_3_gram18_rightRows.map Grid.ofRows
private theorem box12898_3_gram18_right_eq : splitChild? row12898Orientation.signs box12898_3_gram17_left 0 0 7 8 (165430148342290) true = box12898_3_gram18_right := by decide +kernel

private def box12898_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_3_gram19_run0 : Option (Grid 12) := box12898_3_gram19_run0Rows.map Grid.ofRows
private theorem box12898_3_gram19_run0_eq : (box12898_3_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_3_gram19_run0 := by decide +kernel

private theorem box12898_3_gram19_run : box12898_3_gram18_left.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_3_gram19_run0 :=
  box12898_3_gram19_run0_eq

private def box12898_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram19_run0 0 0 6 7 (40382935357842) false).map Grid.toRows)
private def box12898_3_gram19_left : Option (Grid 12) := box12898_3_gram19_leftRows.map Grid.ofRows
private theorem box12898_3_gram19_left_eq : splitChild? row12898Orientation.signs box12898_3_gram19_run0 0 0 6 7 (40382935357842) false = box12898_3_gram19_left := by decide +kernel

private def box12898_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram19_run0 0 0 6 7 (40382935357842) true).map Grid.toRows)
private def box12898_3_gram19_right : Option (Grid 12) := box12898_3_gram19_rightRows.map Grid.ofRows
private theorem box12898_3_gram19_right_eq : splitChild? row12898Orientation.signs box12898_3_gram19_run0 0 0 6 7 (40382935357842) true = box12898_3_gram19_right := by decide +kernel

private def box12898_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram19_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_3_gram20_run0 : Option (Grid 12) := box12898_3_gram20_run0Rows.map Grid.ofRows
private theorem box12898_3_gram20_run0_eq : (box12898_3_gram19_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_3_gram20_run0 := by decide +kernel

private theorem box12898_3_gram20_run : box12898_3_gram19_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_3_gram20_run0 :=
  box12898_3_gram20_run0_eq

private def box12898_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram20_run0 0 0 7 8 (145512409130312) false).map Grid.toRows)
private def box12898_3_gram20_left : Option (Grid 12) := box12898_3_gram20_leftRows.map Grid.ofRows
private theorem box12898_3_gram20_left_eq : splitChild? row12898Orientation.signs box12898_3_gram20_run0 0 0 7 8 (145512409130312) false = box12898_3_gram20_left := by decide +kernel

private def box12898_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram20_run0 0 0 7 8 (145512409130312) true).map Grid.toRows)
private def box12898_3_gram20_right : Option (Grid 12) := box12898_3_gram20_rightRows.map Grid.ofRows
private theorem box12898_3_gram20_right_eq : splitChild? row12898Orientation.signs box12898_3_gram20_run0 0 0 7 8 (145512409130312) true = box12898_3_gram20_right := by decide +kernel

private def box12898_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram20_left.bind (run row12898Orientation.signs 26 0x72a17291a2719271a24197212130321072b932b921979376729591b27230213075b932b993b7b387b18797869783b18370838173))).map Grid.toRows)
private def box12898_3_gram21_run0 : Option (Grid 12) := box12898_3_gram21_run0Rows.map Grid.ofRows
private theorem box12898_3_gram21_run0_eq : (box12898_3_gram20_left.bind (run row12898Orientation.signs 26 0x72a17291a2719271a24197212130321072b932b921979376729591b27230213075b932b993b7b387b18797869783b18370838173)) = box12898_3_gram21_run0 := by decide +kernel

private theorem box12898_3_gram21_run : box12898_3_gram20_left.bind (run row12898Orientation.signs 26 0x72a17291a2719271a24197212130321072b932b921979376729591b27230213075b932b993b7b387b18797869783b18370838173) = box12898_3_gram21_run0 :=
  box12898_3_gram21_run0_eq

def box12898_3_gram21 : Tree 12 := .close 26 0x72a17291a2719271a24197212130321072b932b921979376729591b27230213075b932b993b7b387b18797869783b18370838173
private theorem box12898_3_gram21_checked : box12898_3_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram21_run (by decide +kernel)

private def box12898_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram20_right.bind (run row12898Orientation.signs 16 0x219792769783726393b22130321072b932b92197978393b272b9b38797869783))).map Grid.toRows)
private def box12898_3_gram22_run0 : Option (Grid 12) := box12898_3_gram22_run0Rows.map Grid.ofRows
private theorem box12898_3_gram22_run0_eq : (box12898_3_gram20_right.bind (run row12898Orientation.signs 16 0x219792769783726393b22130321072b932b92197978393b272b9b38797869783)) = box12898_3_gram22_run0 := by decide +kernel

private theorem box12898_3_gram22_run : box12898_3_gram20_right.bind (run row12898Orientation.signs 16 0x219792769783726393b22130321072b932b92197978393b272b9b38797869783) = box12898_3_gram22_run0 :=
  box12898_3_gram22_run0_eq

def box12898_3_gram22 : Tree 12 := .close 16 0x219792769783726393b22130321072b932b92197978393b272b9b38797869783
private theorem box12898_3_gram22_checked : box12898_3_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram22_run (by decide +kernel)

def box12898_3_gram20 : Tree 12 := .split 1 0x7263 7 8 (145512409130312) box12898_3_gram21 box12898_3_gram22
private theorem box12898_3_gram20_checked : box12898_3_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram20_run box12898_3_gram20_left_eq box12898_3_gram20_right_eq box12898_3_gram21_checked box12898_3_gram22_checked

private def box12898_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram19_right.bind (run row12898Orientation.signs 2 0x97867263))).map Grid.toRows)
private def box12898_3_gram23_run0 : Option (Grid 12) := box12898_3_gram23_run0Rows.map Grid.ofRows
private theorem box12898_3_gram23_run0_eq : (box12898_3_gram19_right.bind (run row12898Orientation.signs 2 0x97867263)) = box12898_3_gram23_run0 := by decide +kernel

private theorem box12898_3_gram23_run : box12898_3_gram19_right.bind (run row12898Orientation.signs 2 0x97867263) = box12898_3_gram23_run0 :=
  box12898_3_gram23_run0_eq

private def box12898_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram23_run0 0 0 7 8 (145512409130312) false).map Grid.toRows)
private def box12898_3_gram23_left : Option (Grid 12) := box12898_3_gram23_leftRows.map Grid.ofRows
private theorem box12898_3_gram23_left_eq : splitChild? row12898Orientation.signs box12898_3_gram23_run0 0 0 7 8 (145512409130312) false = box12898_3_gram23_left := by decide +kernel

private def box12898_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram23_run0 0 0 7 8 (145512409130312) true).map Grid.toRows)
private def box12898_3_gram23_right : Option (Grid 12) := box12898_3_gram23_rightRows.map Grid.ofRows
private theorem box12898_3_gram23_right_eq : splitChild? row12898Orientation.signs box12898_3_gram23_run0 0 0 7 8 (145512409130312) true = box12898_3_gram23_right := by decide +kernel

private def box12898_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram23_left.bind (run row12898Orientation.signs 8 0x91b272b9b187978393b8b387b1838173))).map Grid.toRows)
private def box12898_3_gram24_run0 : Option (Grid 12) := box12898_3_gram24_run0Rows.map Grid.ofRows
private theorem box12898_3_gram24_run0_eq : (box12898_3_gram23_left.bind (run row12898Orientation.signs 8 0x91b272b9b187978393b8b387b1838173)) = box12898_3_gram24_run0 := by decide +kernel

private theorem box12898_3_gram24_run : box12898_3_gram23_left.bind (run row12898Orientation.signs 8 0x91b272b9b187978393b8b387b1838173) = box12898_3_gram24_run0 :=
  box12898_3_gram24_run0_eq

private def box12898_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram24_run0 0 0 6 7 (52160270458442) false).map Grid.toRows)
private def box12898_3_gram24_left : Option (Grid 12) := box12898_3_gram24_leftRows.map Grid.ofRows
private theorem box12898_3_gram24_left_eq : splitChild? row12898Orientation.signs box12898_3_gram24_run0 0 0 6 7 (52160270458442) false = box12898_3_gram24_left := by decide +kernel

private def box12898_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram24_run0 0 0 6 7 (52160270458442) true).map Grid.toRows)
private def box12898_3_gram24_right : Option (Grid 12) := box12898_3_gram24_rightRows.map Grid.ofRows
private theorem box12898_3_gram24_right_eq : splitChild? row12898Orientation.signs box12898_3_gram24_run0 0 0 6 7 (52160270458442) true = box12898_3_gram24_right := by decide +kernel

private def box12898_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram24_left.bind (run row12898Orientation.signs 8 0x927692b5b27372633210219797867263))).map Grid.toRows)
private def box12898_3_gram25_run0 : Option (Grid 12) := box12898_3_gram25_run0Rows.map Grid.ofRows
private theorem box12898_3_gram25_run0_eq : (box12898_3_gram24_left.bind (run row12898Orientation.signs 8 0x927692b5b27372633210219797867263)) = box12898_3_gram25_run0 := by decide +kernel

private theorem box12898_3_gram25_run : box12898_3_gram24_left.bind (run row12898Orientation.signs 8 0x927692b5b27372633210219797867263) = box12898_3_gram25_run0 :=
  box12898_3_gram25_run0_eq

def box12898_3_gram25 : Tree 12 := .close 8 0x927692b5b27372633210219797867263
private theorem box12898_3_gram25_checked : box12898_3_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram25_run (by decide +kernel)

private def box12898_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram24_right.bind (run row12898Orientation.signs 16 0x10636172607270626032726160312130321061a7217661a37183619881a3a376))).map Grid.toRows)
private def box12898_3_gram26_run0 : Option (Grid 12) := box12898_3_gram26_run0Rows.map Grid.ofRows
private theorem box12898_3_gram26_run0_eq : (box12898_3_gram24_right.bind (run row12898Orientation.signs 16 0x10636172607270626032726160312130321061a7217661a37183619881a3a376)) = box12898_3_gram26_run0 := by decide +kernel

private theorem box12898_3_gram26_run : box12898_3_gram24_right.bind (run row12898Orientation.signs 16 0x10636172607270626032726160312130321061a7217661a37183619881a3a376) = box12898_3_gram26_run0 :=
  box12898_3_gram26_run0_eq

def box12898_3_gram26 : Tree 12 := .close 16 0x10636172607270626032726160312130321061a7217661a37183619881a3a376
private theorem box12898_3_gram26_checked : box12898_3_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram26_run (by decide +kernel)

def box12898_3_gram24 : Tree 12 := .split 8 0x91b272b9b187978393b8b387b1838173 6 7 (52160270458442) box12898_3_gram25 box12898_3_gram26
private theorem box12898_3_gram24_checked : box12898_3_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram24_run box12898_3_gram24_left_eq box12898_3_gram24_right_eq box12898_3_gram25_checked box12898_3_gram26_checked

private def box12898_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram23_right.bind (run row12898Orientation.signs 21 0x3210219792763276978372632130321072b932b921979376978393b2213072b932b993b8b38797869783))).map Grid.toRows)
private def box12898_3_gram27_run0 : Option (Grid 12) := box12898_3_gram27_run0Rows.map Grid.ofRows
private theorem box12898_3_gram27_run0_eq : (box12898_3_gram23_right.bind (run row12898Orientation.signs 21 0x3210219792763276978372632130321072b932b921979376978393b2213072b932b993b8b38797869783)) = box12898_3_gram27_run0 := by decide +kernel

private theorem box12898_3_gram27_run : box12898_3_gram23_right.bind (run row12898Orientation.signs 21 0x3210219792763276978372632130321072b932b921979376978393b2213072b932b993b8b38797869783) = box12898_3_gram27_run0 :=
  box12898_3_gram27_run0_eq

def box12898_3_gram27 : Tree 12 := .close 21 0x3210219792763276978372632130321072b932b921979376978393b2213072b932b993b8b38797869783
private theorem box12898_3_gram27_checked : box12898_3_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram27_run (by decide +kernel)

def box12898_3_gram23 : Tree 12 := .split 2 0x97867263 7 8 (145512409130312) box12898_3_gram24 box12898_3_gram27
private theorem box12898_3_gram23_checked : box12898_3_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram23_run box12898_3_gram23_left_eq box12898_3_gram23_right_eq box12898_3_gram24_checked box12898_3_gram27_checked

def box12898_3_gram19 : Tree 12 := .split 2 0x93b8b387 6 7 (40382935357842) box12898_3_gram20 box12898_3_gram23
private theorem box12898_3_gram19_checked : box12898_3_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram19_run box12898_3_gram19_left_eq box12898_3_gram19_right_eq box12898_3_gram20_checked box12898_3_gram23_checked

private def box12898_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_3_gram28_run0 : Option (Grid 12) := box12898_3_gram28_run0Rows.map Grid.ofRows
private theorem box12898_3_gram28_run0_eq : (box12898_3_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_3_gram28_run0 := by decide +kernel

private theorem box12898_3_gram28_run : box12898_3_gram18_right.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_3_gram28_run0 :=
  box12898_3_gram28_run0_eq

private def box12898_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram28_run0 0 0 6 7 (40382935357842) false).map Grid.toRows)
private def box12898_3_gram28_left : Option (Grid 12) := box12898_3_gram28_leftRows.map Grid.ofRows
private theorem box12898_3_gram28_left_eq : splitChild? row12898Orientation.signs box12898_3_gram28_run0 0 0 6 7 (40382935357842) false = box12898_3_gram28_left := by decide +kernel

private def box12898_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram28_run0 0 0 6 7 (40382935357842) true).map Grid.toRows)
private def box12898_3_gram28_right : Option (Grid 12) := box12898_3_gram28_rightRows.map Grid.ofRows
private theorem box12898_3_gram28_right_eq : splitChild? row12898Orientation.signs box12898_3_gram28_run0 0 0 6 7 (40382935357842) true = box12898_3_gram28_right := by decide +kernel

private def box12898_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram28_left.bind (run row12898Orientation.signs 6 0xa27672b964a89786a8767263))).map Grid.toRows)
private def box12898_3_gram29_run0 : Option (Grid 12) := box12898_3_gram29_run0Rows.map Grid.ofRows
private theorem box12898_3_gram29_run0_eq : (box12898_3_gram28_left.bind (run row12898Orientation.signs 6 0xa27672b964a89786a8767263)) = box12898_3_gram29_run0 := by decide +kernel

private theorem box12898_3_gram29_run : box12898_3_gram28_left.bind (run row12898Orientation.signs 6 0xa27672b964a89786a8767263) = box12898_3_gram29_run0 :=
  box12898_3_gram29_run0_eq

private def box12898_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram29_run0 0 0 7 8 (185347887554267) false).map Grid.toRows)
private def box12898_3_gram29_left : Option (Grid 12) := box12898_3_gram29_leftRows.map Grid.ofRows
private theorem box12898_3_gram29_left_eq : splitChild? row12898Orientation.signs box12898_3_gram29_run0 0 0 7 8 (185347887554267) false = box12898_3_gram29_left := by decide +kernel

private def box12898_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram29_run0 0 0 7 8 (185347887554267) true).map Grid.toRows)
private def box12898_3_gram29_right : Option (Grid 12) := box12898_3_gram29_rightRows.map Grid.ofRows
private theorem box12898_3_gram29_right_eq : splitChild? row12898Orientation.signs box12898_3_gram29_run0 0 0 7 8 (185347887554267) true = box12898_3_gram29_right := by decide +kernel

private def box12898_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram29_left.bind (run row12898Orientation.signs 17 0x2197927691769783726393b291726172729132419721213032b942a8b38784969783))).map Grid.toRows)
private def box12898_3_gram30_run0 : Option (Grid 12) := box12898_3_gram30_run0Rows.map Grid.ofRows
private theorem box12898_3_gram30_run0_eq : (box12898_3_gram29_left.bind (run row12898Orientation.signs 17 0x2197927691769783726393b291726172729132419721213032b942a8b38784969783)) = box12898_3_gram30_run0 := by decide +kernel

private theorem box12898_3_gram30_run : box12898_3_gram29_left.bind (run row12898Orientation.signs 17 0x2197927691769783726393b291726172729132419721213032b942a8b38784969783) = box12898_3_gram30_run0 :=
  box12898_3_gram30_run0_eq

def box12898_3_gram30 : Tree 12 := .close 17 0x2197927691769783726393b291726172729132419721213032b942a8b38784969783
private theorem box12898_3_gram30_checked : box12898_3_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram30_run (by decide +kernel)

private def box12898_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram29_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_3_gram31_run0 : Option (Grid 12) := box12898_3_gram31_run0Rows.map Grid.ofRows
private theorem box12898_3_gram31_run0_eq : (box12898_3_gram29_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_3_gram31_run0 := by decide +kernel

private theorem box12898_3_gram31_run : box12898_3_gram29_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_3_gram31_run0 :=
  box12898_3_gram31_run0_eq

def box12898_3_gram31 : Tree 12 := .close 1 0x8076
private theorem box12898_3_gram31_checked : box12898_3_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram31_run (by decide +kernel)

def box12898_3_gram29 : Tree 12 := .split 6 0xa27672b964a89786a8767263 7 8 (185347887554267) box12898_3_gram30 box12898_3_gram31
private theorem box12898_3_gram29_checked : box12898_3_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram29_run box12898_3_gram29_left_eq box12898_3_gram29_right_eq box12898_3_gram30_checked box12898_3_gram31_checked

private def box12898_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram28_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_3_gram32_run0 : Option (Grid 12) := box12898_3_gram32_run0Rows.map Grid.ofRows
private theorem box12898_3_gram32_run0_eq : (box12898_3_gram28_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_3_gram32_run0 := by decide +kernel

private theorem box12898_3_gram32_run : box12898_3_gram28_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_3_gram32_run0 :=
  box12898_3_gram32_run0_eq

def box12898_3_gram32 : Tree 12 := .close 1 0x8076
private theorem box12898_3_gram32_checked : box12898_3_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram32_run (by decide +kernel)

def box12898_3_gram28 : Tree 12 := .split 3 0x978393b8b387 6 7 (40382935357842) box12898_3_gram29 box12898_3_gram32
private theorem box12898_3_gram28_checked : box12898_3_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram28_run box12898_3_gram28_left_eq box12898_3_gram28_right_eq box12898_3_gram29_checked box12898_3_gram32_checked

def box12898_3_gram18 : Tree 12 := .split 0 0x0 7 8 (165430148342290) box12898_3_gram19 box12898_3_gram28
private theorem box12898_3_gram18_checked : box12898_3_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram18_run box12898_3_gram18_left_eq box12898_3_gram18_right_eq box12898_3_gram19_checked box12898_3_gram28_checked

private def box12898_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram17_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_3_gram33_run0 : Option (Grid 12) := box12898_3_gram33_run0Rows.map Grid.ofRows
private theorem box12898_3_gram33_run0_eq : (box12898_3_gram17_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_3_gram33_run0 := by decide +kernel

private theorem box12898_3_gram33_run : box12898_3_gram17_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_3_gram33_run0 :=
  box12898_3_gram33_run0_eq

private def box12898_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram33_run0 0 0 7 8 (151856492402568) false).map Grid.toRows)
private def box12898_3_gram33_left : Option (Grid 12) := box12898_3_gram33_leftRows.map Grid.ofRows
private theorem box12898_3_gram33_left_eq : splitChild? row12898Orientation.signs box12898_3_gram33_run0 0 0 7 8 (151856492402568) false = box12898_3_gram33_left := by decide +kernel

private def box12898_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram33_run0 0 0 7 8 (151856492402568) true).map Grid.toRows)
private def box12898_3_gram33_right : Option (Grid 12) := box12898_3_gram33_rightRows.map Grid.ofRows
private theorem box12898_3_gram33_right_eq : splitChild? row12898Orientation.signs box12898_3_gram33_run0 0 0 7 8 (151856492402568) true = box12898_3_gram33_right := by decide +kernel

private def box12898_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram33_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173))).map Grid.toRows)
private def box12898_3_gram34_run0 : Option (Grid 12) := box12898_3_gram34_run0Rows.map Grid.ofRows
private theorem box12898_3_gram34_run0_eq : (box12898_3_gram33_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173)) = box12898_3_gram34_run0 := by decide +kernel

private theorem box12898_3_gram34_run : box12898_3_gram33_left.bind (run row12898Orientation.signs 4 0x91b2b183b3878173) = box12898_3_gram34_run0 :=
  box12898_3_gram34_run0_eq

private def box12898_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram34_run0 0 0 6 7 (87492275760242) false).map Grid.toRows)
private def box12898_3_gram34_left : Option (Grid 12) := box12898_3_gram34_leftRows.map Grid.ofRows
private theorem box12898_3_gram34_left_eq : splitChild? row12898Orientation.signs box12898_3_gram34_run0 0 0 6 7 (87492275760242) false = box12898_3_gram34_left := by decide +kernel

private def box12898_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_3_gram34_run0 0 0 6 7 (87492275760242) true).map Grid.toRows)
private def box12898_3_gram34_right : Option (Grid 12) := box12898_3_gram34_rightRows.map Grid.ofRows
private theorem box12898_3_gram34_right_eq : splitChild? row12898Orientation.signs box12898_3_gram34_run0 0 0 6 7 (87492275760242) true = box12898_3_gram34_right := by decide +kernel

private def box12898_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram34_left.bind (run row12898Orientation.signs 10 0x312032762176726172b961a7619881a39786a376))).map Grid.toRows)
private def box12898_3_gram35_run0 : Option (Grid 12) := box12898_3_gram35_run0Rows.map Grid.ofRows
private theorem box12898_3_gram35_run0_eq : (box12898_3_gram34_left.bind (run row12898Orientation.signs 10 0x312032762176726172b961a7619881a39786a376)) = box12898_3_gram35_run0 := by decide +kernel

private theorem box12898_3_gram35_run : box12898_3_gram34_left.bind (run row12898Orientation.signs 10 0x312032762176726172b961a7619881a39786a376) = box12898_3_gram35_run0 :=
  box12898_3_gram35_run0_eq

def box12898_3_gram35 : Tree 12 := .close 10 0x312032762176726172b961a7619881a39786a376
private theorem box12898_3_gram35_checked : box12898_3_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box12898_3_gram35_run (by decide +kernel)

private def box12898_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram34_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_3_gram36_run0 : Option (Grid 12) := box12898_3_gram36_run0Rows.map Grid.ofRows
private theorem box12898_3_gram36_run0_eq : (box12898_3_gram34_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_3_gram36_run0 := by decide +kernel

private theorem box12898_3_gram36_run : box12898_3_gram34_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_3_gram36_run0 :=
  box12898_3_gram36_run0_eq

def box12898_3_gram36 : Tree 12 := .close 1 0x8076
private theorem box12898_3_gram36_checked : box12898_3_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram36_run (by decide +kernel)

def box12898_3_gram34 : Tree 12 := .split 4 0x91b2b183b3878173 6 7 (87492275760242) box12898_3_gram35 box12898_3_gram36
private theorem box12898_3_gram34_checked : box12898_3_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram34_run box12898_3_gram34_left_eq box12898_3_gram34_right_eq box12898_3_gram35_checked box12898_3_gram36_checked

private def box12898_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram33_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_3_gram37_run0 : Option (Grid 12) := box12898_3_gram37_run0Rows.map Grid.ofRows
private theorem box12898_3_gram37_run0_eq : (box12898_3_gram33_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_3_gram37_run0 := by decide +kernel

private theorem box12898_3_gram37_run : box12898_3_gram33_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_3_gram37_run0 :=
  box12898_3_gram37_run0_eq

def box12898_3_gram37 : Tree 12 := .close 1 0x8076
private theorem box12898_3_gram37_checked : box12898_3_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram37_run (by decide +kernel)

def box12898_3_gram33 : Tree 12 := .split 1 0x7263 7 8 (151856492402568) box12898_3_gram34 box12898_3_gram37
private theorem box12898_3_gram33_checked : box12898_3_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram33_run box12898_3_gram33_left_eq box12898_3_gram33_right_eq box12898_3_gram34_checked box12898_3_gram37_checked

def box12898_3_gram17 : Tree 12 := .split 0 0x0 6 7 (63937605559042) box12898_3_gram18 box12898_3_gram33
private theorem box12898_3_gram17_checked : box12898_3_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_3_gram17_run box12898_3_gram17_left_eq box12898_3_gram17_right_eq box12898_3_gram18_checked box12898_3_gram33_checked

def box12898_3_gram1 : Tree 12 := .split 0 0x0 7 8 (125594669918335) box12898_3_gram2 box12898_3_gram17
private theorem box12898_3_gram1_checked : box12898_3_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_3_gram1_run box12898_3_gram1_left_eq box12898_3_gram1_right_eq box12898_3_gram2_checked box12898_3_gram17_checked

private def box12898_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_3_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173))).map Grid.toRows)
private def box12898_3_gram38_run0 : Option (Grid 12) := box12898_3_gram38_run0Rows.map Grid.ofRows
private theorem box12898_3_gram38_run0_eq : (box12898_3_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173)) = box12898_3_gram38_run0 := by decide +kernel

private theorem box12898_3_gram38_run : box12898_3_gram0_right.bind (run row12898Orientation.signs 10 0x619491b264988496b183816364a161a7b3766173) = box12898_3_gram38_run0 :=
  box12898_3_gram38_run0_eq

def box12898_3_gram38 : Tree 12 := .close 10 0x619491b264988496b183816364a161a7b3766173
private theorem box12898_3_gram38_checked : box12898_3_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_3_gram38_run (by decide +kernel)

def box12898_3_gram0 : Tree 12 := .split 9 0x61302130326060323260b295a263a9426032 6 7 (111046945961443) box12898_3_gram1 box12898_3_gram38
private theorem box12898_3_gram0_checked : box12898_3_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_3_start = true :=
  Tree.checkToFrom_split_eq box12898_3_gram0_run box12898_3_gram0_left_eq box12898_3_gram0_right_eq box12898_3_gram1_checked box12898_3_gram38_checked

def box12898_3 : CoherenceTree 12 := .box box12898_3_gram0

theorem box12898_3_checked : box12898_3.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12898_3_gram0)
    box12898_3_start_eq box12898_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11175_5_start : Option (Grid 12) := box11175_5_startRows.map Grid.ofRows
private theorem box11175_5_start_eq : (some (angleStart row11175Pattern row11175Cuts (205635062673177, 206004498580110))) = box11175_5_start := by decide +kernel

private def box11175_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_start.bind (run row11175Orientation.signs 15 0x72b9b285321082b5b285b3712140b19782b5b2854021b1a7b17387b9b7a9))).map Grid.toRows)
private def box11175_5_gram0_run0 : Option (Grid 12) := box11175_5_gram0_run0Rows.map Grid.ofRows
private theorem box11175_5_gram0_run0_eq : (box11175_5_start.bind (run row11175Orientation.signs 15 0x72b9b285321082b5b285b3712140b19782b5b2854021b1a7b17387b9b7a9)) = box11175_5_gram0_run0 := by decide +kernel

private theorem box11175_5_gram0_run : box11175_5_start.bind (run row11175Orientation.signs 15 0x72b9b285321082b5b285b3712140b19782b5b2854021b1a7b17387b9b7a9) = box11175_5_gram0_run0 :=
  box11175_5_gram0_run0_eq

private def box11175_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram0_run0 0 0 3 6 (101639198689906) false).map Grid.toRows)
private def box11175_5_gram0_left : Option (Grid 12) := box11175_5_gram0_leftRows.map Grid.ofRows
private theorem box11175_5_gram0_left_eq : splitChild? row11175Orientation.signs box11175_5_gram0_run0 0 0 3 6 (101639198689906) false = box11175_5_gram0_left := by decide +kernel

private def box11175_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram0_run0 0 0 3 6 (101639198689906) true).map Grid.toRows)
private def box11175_5_gram0_right : Option (Grid 12) := box11175_5_gram0_rightRows.map Grid.ofRows
private theorem box11175_5_gram0_right_eq : splitChild? row11175Orientation.signs box11175_5_gram0_run0 0 0 3 6 (101639198689906) true = box11175_5_gram0_right := by decide +kernel

private theorem box11175_5_gram1_run : box11175_5_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_5_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_5_gram0_left

private def box11175_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram0_left 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11175_5_gram1_left : Option (Grid 12) := box11175_5_gram1_leftRows.map Grid.ofRows
private theorem box11175_5_gram1_left_eq : splitChild? row11175Orientation.signs box11175_5_gram0_left 0 0 3 4 (101186307127954) false = box11175_5_gram1_left := by decide +kernel

private def box11175_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram0_left 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11175_5_gram1_right : Option (Grid 12) := box11175_5_gram1_rightRows.map Grid.ofRows
private theorem box11175_5_gram1_right_eq : splitChild? row11175Orientation.signs box11175_5_gram0_left 0 0 3 4 (101186307127954) true = box11175_5_gram1_right := by decide +kernel

private theorem box11175_5_gram2_run : box11175_5_gram1_left.bind (run row11175Orientation.signs 0 0x0) = box11175_5_gram1_left :=
  run_from_zero row11175Orientation.signs 0 box11175_5_gram1_left

private def box11175_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram1_left 0 0 3 6 (60311376463796) false).map Grid.toRows)
private def box11175_5_gram2_left : Option (Grid 12) := box11175_5_gram2_leftRows.map Grid.ofRows
private theorem box11175_5_gram2_left_eq : splitChild? row11175Orientation.signs box11175_5_gram1_left 0 0 3 6 (60311376463796) false = box11175_5_gram2_left := by decide +kernel

private def box11175_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram1_left 0 0 3 6 (60311376463796) true).map Grid.toRows)
private def box11175_5_gram2_right : Option (Grid 12) := box11175_5_gram2_rightRows.map Grid.ofRows
private theorem box11175_5_gram2_right_eq : splitChild? row11175Orientation.signs box11175_5_gram1_left 0 0 3 6 (60311376463796) true = box11175_5_gram2_right := by decide +kernel

private def box11175_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram2_left.bind (run row11175Orientation.signs 2 0xb6736031))).map Grid.toRows)
private def box11175_5_gram3_run0 : Option (Grid 12) := box11175_5_gram3_run0Rows.map Grid.ofRows
private theorem box11175_5_gram3_run0_eq : (box11175_5_gram2_left.bind (run row11175Orientation.signs 2 0xb6736031)) = box11175_5_gram3_run0 := by decide +kernel

private theorem box11175_5_gram3_run : box11175_5_gram2_left.bind (run row11175Orientation.signs 2 0xb6736031) = box11175_5_gram3_run0 :=
  box11175_5_gram3_run0_eq

private def box11175_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram3_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11175_5_gram3_left : Option (Grid 12) := box11175_5_gram3_leftRows.map Grid.ofRows
private theorem box11175_5_gram3_left_eq : splitChild? row11175Orientation.signs box11175_5_gram3_run0 0 0 3 4 (60084930682820) false = box11175_5_gram3_left := by decide +kernel

private def box11175_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram3_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11175_5_gram3_right : Option (Grid 12) := box11175_5_gram3_rightRows.map Grid.ofRows
private theorem box11175_5_gram3_right_eq : splitChild? row11175Orientation.signs box11175_5_gram3_run0 0 0 3 4 (60084930682820) true = box11175_5_gram3_right := by decide +kernel

private def box11175_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram3_left.bind (run row11175Orientation.signs 4 0x6032324021404031))).map Grid.toRows)
private def box11175_5_gram4_run0 : Option (Grid 12) := box11175_5_gram4_run0Rows.map Grid.ofRows
private theorem box11175_5_gram4_run0_eq : (box11175_5_gram3_left.bind (run row11175Orientation.signs 4 0x6032324021404031)) = box11175_5_gram4_run0 := by decide +kernel

private theorem box11175_5_gram4_run : box11175_5_gram3_left.bind (run row11175Orientation.signs 4 0x6032324021404031) = box11175_5_gram4_run0 :=
  box11175_5_gram4_run0_eq

private def box11175_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram4_run0 0 0 3 6 (39647465350741) false).map Grid.toRows)
private def box11175_5_gram4_left : Option (Grid 12) := box11175_5_gram4_leftRows.map Grid.ofRows
private theorem box11175_5_gram4_left_eq : splitChild? row11175Orientation.signs box11175_5_gram4_run0 0 0 3 6 (39647465350741) false = box11175_5_gram4_left := by decide +kernel

private def box11175_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram4_run0 0 0 3 6 (39647465350741) true).map Grid.toRows)
private def box11175_5_gram4_right : Option (Grid 12) := box11175_5_gram4_rightRows.map Grid.ofRows
private theorem box11175_5_gram4_right_eq : splitChild? row11175Orientation.signs box11175_5_gram4_run0 0 0 3 6 (39647465350741) true = box11175_5_gram4_right := by decide +kernel

private def box11175_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram4_left.bind (run row11175Orientation.signs 17 0x82b5b28582545463b263b6535462b6526532b671b3713210b673b173716321633260))).map Grid.toRows)
private def box11175_5_gram5_run0 : Option (Grid 12) := box11175_5_gram5_run0Rows.map Grid.ofRows
private theorem box11175_5_gram5_run0_eq : (box11175_5_gram4_left.bind (run row11175Orientation.signs 17 0x82b5b28582545463b263b6535462b6526532b671b3713210b673b173716321633260)) = box11175_5_gram5_run0 := by decide +kernel

private theorem box11175_5_gram5_run : box11175_5_gram4_left.bind (run row11175Orientation.signs 17 0x82b5b28582545463b263b6535462b6526532b671b3713210b673b173716321633260) = box11175_5_gram5_run0 :=
  box11175_5_gram5_run0_eq

def box11175_5_gram5 : Tree 12 := .close 17 0x82b5b28582545463b263b6535462b6526532b671b3713210b673b173716321633260
private theorem box11175_5_gram5_checked : box11175_5_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11175_5_gram5_run (by decide +kernel)

private def box11175_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram4_right.bind (run row11175Orientation.signs 32 0x8652653286203210217682b5b2712130321072b992b7b2972176b28572632130321072b992b7217682b5b28572b992b782b5b285b27172b992b782b5b28572632163b271326082b5726321636032b271326072632163603232606031))).map Grid.toRows)
private def box11175_5_gram6_run0 : Option (Grid 12) := box11175_5_gram6_run0Rows.map Grid.ofRows
private theorem box11175_5_gram6_run0_eq : (box11175_5_gram4_right.bind (run row11175Orientation.signs 32 0x8652653286203210217682b5b2712130321072b992b7b2972176b28572632130321072b992b7217682b5b28572b992b782b5b285b27172b992b782b5b28572632163b271326082b5726321636032b271326072632163603232606031)) = box11175_5_gram6_run0 := by decide +kernel

private def box11175_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram6_run0.bind (run row11175Orientation.signs 14 0x8652653286203210217682b5b2712130321072b992b7b2972176b285))).map Grid.toRows)
private def box11175_5_gram6_run32 : Option (Grid 12) := box11175_5_gram6_run32Rows.map Grid.ofRows
private theorem box11175_5_gram6_run32_eq : (box11175_5_gram6_run0.bind (run row11175Orientation.signs 14 0x8652653286203210217682b5b2712130321072b992b7b2972176b285)) = box11175_5_gram6_run32 := by decide +kernel

private theorem box11175_5_gram6_run : box11175_5_gram4_right.bind (run row11175Orientation.signs 46 0x8652653286203210217682b5b2712130321072b992b7b2972176b28572632130321072b992b7217682b5b28572b992b782b5b285b27172b992b782b5b28572632163b271326082b5726321636032b271326072632163603232606031) = box11175_5_gram6_run32 :=
  run_from_eq row11175Orientation.signs 32 14 0x8652653286203210217682b5b2712130321072b992b7b2972176b28572632130321072b992b7217682b5b28572b992b782b5b285b27172b992b782b5b28572632163b271326082b5726321636032b271326072632163603232606031 box11175_5_gram6_run0_eq (box11175_5_gram6_run32_eq)

def box11175_5_gram6 : Tree 12 := .close 46 0x8652653286203210217682b5b2712130321072b992b7b2972176b28572632130321072b992b7217682b5b28572b992b782b5b285b27172b992b782b5b28572632163b271326082b5726321636032b271326072632163603232606031
private theorem box11175_5_gram6_checked : box11175_5_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11175_5_gram6_run (by decide +kernel)

def box11175_5_gram4 : Tree 12 := .split 4 0x6032324021404031 3 6 (39647465350741) box11175_5_gram5 box11175_5_gram6
private theorem box11175_5_gram4_checked : box11175_5_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_5_gram4_run box11175_5_gram4_left_eq box11175_5_gram4_right_eq box11175_5_gram5_checked box11175_5_gram6_checked

private def box11175_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram3_right.bind (run row11175Orientation.signs 8 0x31b6b176b365b653b652653232404031))).map Grid.toRows)
private def box11175_5_gram7_run0 : Option (Grid 12) := box11175_5_gram7_run0Rows.map Grid.ofRows
private theorem box11175_5_gram7_run0_eq : (box11175_5_gram3_right.bind (run row11175Orientation.signs 8 0x31b6b176b365b653b652653232404031)) = box11175_5_gram7_run0 := by decide +kernel

private theorem box11175_5_gram7_run : box11175_5_gram3_right.bind (run row11175Orientation.signs 8 0x31b6b176b365b653b652653232404031) = box11175_5_gram7_run0 :=
  box11175_5_gram7_run0_eq

def box11175_5_gram7 : Tree 12 := .close 8 0x31b6b176b365b653b652653232404031
private theorem box11175_5_gram7_checked : box11175_5_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_5_gram7_run (by decide +kernel)

def box11175_5_gram3 : Tree 12 := .split 2 0xb6736031 3 4 (60084930682820) box11175_5_gram4 box11175_5_gram7
private theorem box11175_5_gram3_checked : box11175_5_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_5_gram3_run box11175_5_gram3_left_eq box11175_5_gram3_right_eq box11175_5_gram4_checked box11175_5_gram7_checked

private def box11175_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram2_right.bind (run row11175Orientation.signs 1 0xb673))).map Grid.toRows)
private def box11175_5_gram8_run0 : Option (Grid 12) := box11175_5_gram8_run0Rows.map Grid.ofRows
private theorem box11175_5_gram8_run0_eq : (box11175_5_gram2_right.bind (run row11175Orientation.signs 1 0xb673)) = box11175_5_gram8_run0 := by decide +kernel

private theorem box11175_5_gram8_run : box11175_5_gram2_right.bind (run row11175Orientation.signs 1 0xb673) = box11175_5_gram8_run0 :=
  box11175_5_gram8_run0_eq

private def box11175_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram8_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11175_5_gram8_left : Option (Grid 12) := box11175_5_gram8_leftRows.map Grid.ofRows
private theorem box11175_5_gram8_left_eq : splitChild? row11175Orientation.signs box11175_5_gram8_run0 0 0 3 4 (60084930682820) false = box11175_5_gram8_left := by decide +kernel

private def box11175_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_5_gram8_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11175_5_gram8_right : Option (Grid 12) := box11175_5_gram8_rightRows.map Grid.ofRows
private theorem box11175_5_gram8_right_eq : splitChild? row11175Orientation.signs box11175_5_gram8_run0 0 0 3 4 (60084930682820) true = box11175_5_gram8_right := by decide +kernel

private def box11175_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram8_left.bind (run row11175Orientation.signs 15 0xb9727261213032103276217672b992b7b28582b5b2717263324021404031))).map Grid.toRows)
private def box11175_5_gram9_run0 : Option (Grid 12) := box11175_5_gram9_run0Rows.map Grid.ofRows
private theorem box11175_5_gram9_run0_eq : (box11175_5_gram8_left.bind (run row11175Orientation.signs 15 0xb9727261213032103276217672b992b7b28582b5b2717263324021404031)) = box11175_5_gram9_run0 := by decide +kernel

private theorem box11175_5_gram9_run : box11175_5_gram8_left.bind (run row11175Orientation.signs 15 0xb9727261213032103276217672b992b7b28582b5b2717263324021404031) = box11175_5_gram9_run0 :=
  box11175_5_gram9_run0_eq

def box11175_5_gram9 : Tree 12 := .close 15 0xb9727261213032103276217672b992b7b28582b5b2717263324021404031
private theorem box11175_5_gram9_checked : box11175_5_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box11175_5_gram9_run (by decide +kernel)

private def box11175_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram8_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031))).map Grid.toRows)
private def box11175_5_gram10_run0 : Option (Grid 12) := box11175_5_gram10_run0Rows.map Grid.ofRows
private theorem box11175_5_gram10_run0_eq : (box11175_5_gram8_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031)) = box11175_5_gram10_run0 := by decide +kernel

private theorem box11175_5_gram10_run : box11175_5_gram8_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031) = box11175_5_gram10_run0 :=
  box11175_5_gram10_run0_eq

def box11175_5_gram10 : Tree 12 := .close 5 0xb653b652653232404031
private theorem box11175_5_gram10_checked : box11175_5_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11175_5_gram10_run (by decide +kernel)

def box11175_5_gram8 : Tree 12 := .split 1 0xb673 3 4 (60084930682820) box11175_5_gram9 box11175_5_gram10
private theorem box11175_5_gram8_checked : box11175_5_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_5_gram8_run box11175_5_gram8_left_eq box11175_5_gram8_right_eq box11175_5_gram9_checked box11175_5_gram10_checked

def box11175_5_gram2 : Tree 12 := .split 0 0x0 3 6 (60311376463796) box11175_5_gram3 box11175_5_gram8
private theorem box11175_5_gram2_checked : box11175_5_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_5_gram2_run box11175_5_gram2_left_eq box11175_5_gram2_right_eq box11175_5_gram3_checked box11175_5_gram8_checked

private def box11175_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_5_gram11_run0 : Option (Grid 12) := box11175_5_gram11_run0Rows.map Grid.ofRows
private theorem box11175_5_gram11_run0_eq : (box11175_5_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_5_gram11_run0 := by decide +kernel

private theorem box11175_5_gram11_run : box11175_5_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_5_gram11_run0 :=
  box11175_5_gram11_run0_eq

def box11175_5_gram11 : Tree 12 := .close 1 0x3041
private theorem box11175_5_gram11_checked : box11175_5_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_5_gram11_run (by decide +kernel)

def box11175_5_gram1 : Tree 12 := .split 0 0x0 3 4 (101186307127954) box11175_5_gram2 box11175_5_gram11
private theorem box11175_5_gram1_checked : box11175_5_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_5_gram1_run box11175_5_gram1_left_eq box11175_5_gram1_right_eq box11175_5_gram2_checked box11175_5_gram11_checked

private def box11175_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_5_gram0_right.bind (run row11175Orientation.signs 12 0x21b7218782b5b17381b2b172b27172612130b39893763276))).map Grid.toRows)
private def box11175_5_gram12_run0 : Option (Grid 12) := box11175_5_gram12_run0Rows.map Grid.ofRows
private theorem box11175_5_gram12_run0_eq : (box11175_5_gram0_right.bind (run row11175Orientation.signs 12 0x21b7218782b5b17381b2b172b27172612130b39893763276)) = box11175_5_gram12_run0 := by decide +kernel

private theorem box11175_5_gram12_run : box11175_5_gram0_right.bind (run row11175Orientation.signs 12 0x21b7218782b5b17381b2b172b27172612130b39893763276) = box11175_5_gram12_run0 :=
  box11175_5_gram12_run0_eq

def box11175_5_gram12 : Tree 12 := .close 12 0x21b7218782b5b17381b2b172b27172612130b39893763276
private theorem box11175_5_gram12_checked : box11175_5_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_5_gram12_run (by decide +kernel)

def box11175_5_gram0 : Tree 12 := .split 15 0x72b9b285321082b5b285b3712140b19782b5b2854021b1a7b17387b9b7a9 3 6 (101639198689906) box11175_5_gram1 box11175_5_gram12
private theorem box11175_5_gram0_checked : box11175_5_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_5_start = true :=
  Tree.checkToFrom_split_eq box11175_5_gram0_run box11175_5_gram0_left_eq box11175_5_gram0_right_eq box11175_5_gram1_checked box11175_5_gram12_checked

def box11175_5 : CoherenceTree 12 := .box box11175_5_gram0

theorem box11175_5_checked : box11175_5.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11175_5_gram0)
    box11175_5_start_eq box11175_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

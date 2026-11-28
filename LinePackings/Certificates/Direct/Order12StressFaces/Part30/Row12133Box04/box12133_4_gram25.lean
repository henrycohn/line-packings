module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_4_gram25_run : box12133_4_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram3_right

private def box12133_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram3_right 0 0 1 8 (68282247473649) false).map Grid.toRows)
private def box12133_4_gram25_left : Option (Grid 12) := box12133_4_gram25_leftRows.map Grid.ofRows
private theorem box12133_4_gram25_left_eq : splitChild? row12133Orientation.signs box12133_4_gram3_right 0 0 1 8 (68282247473649) false = box12133_4_gram25_left := by decide +kernel

private def box12133_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram3_right 0 0 1 8 (68282247473649) true).map Grid.toRows)
private def box12133_4_gram25_right : Option (Grid 12) := box12133_4_gram25_rightRows.map Grid.ofRows
private theorem box12133_4_gram25_right_eq : splitChild? row12133Orientation.signs box12133_4_gram3_right 0 0 1 8 (68282247473649) true = box12133_4_gram25_right := by decide +kernel

private def box12133_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram25_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731))).map Grid.toRows)
private def box12133_4_gram26_run0 : Option (Grid 12) := box12133_4_gram26_run0Rows.map Grid.ofRows
private theorem box12133_4_gram26_run0_eq : (box12133_4_gram25_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731)) = box12133_4_gram26_run0 := by decide +kernel

private theorem box12133_4_gram26_run : box12133_4_gram25_left.bind (run row12133Orientation.signs 5 0x96b88671a04161838731) = box12133_4_gram26_run0 :=
  box12133_4_gram26_run0_eq

private def box12133_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram26_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram26_left : Option (Grid 12) := box12133_4_gram26_leftRows.map Grid.ofRows
private theorem box12133_4_gram26_left_eq : splitChild? row12133Orientation.signs box12133_4_gram26_run0 0 0 4 8 (56947844126972) false = box12133_4_gram26_left := by decide +kernel

private def box12133_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram26_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram26_right : Option (Grid 12) := box12133_4_gram26_rightRows.map Grid.ofRows
private theorem box12133_4_gram26_right_eq : splitChild? row12133Orientation.signs box12133_4_gram26_run0 0 0 4 8 (56947844126972) true = box12133_4_gram26_right := by decide +kernel

private def box12133_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram26_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081))).map Grid.toRows)
private def box12133_4_gram27_run0 : Option (Grid 12) := box12133_4_gram27_run0Rows.map Grid.ofRows
private theorem box12133_4_gram27_run0_eq : (box12133_4_gram26_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081)) = box12133_4_gram27_run0 := by decide +kernel

private theorem box12133_4_gram27_run : box12133_4_gram26_left.bind (run row12133Orientation.signs 5 0xa081a0414210b4984081) = box12133_4_gram27_run0 :=
  box12133_4_gram27_run0_eq

private def box12133_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram27_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram27_left : Option (Grid 12) := box12133_4_gram27_leftRows.map Grid.ofRows
private theorem box12133_4_gram27_left_eq : splitChild? row12133Orientation.signs box12133_4_gram27_run0 0 0 1 10 (88303735957384) false = box12133_4_gram27_left := by decide +kernel

private def box12133_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram27_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram27_right : Option (Grid 12) := box12133_4_gram27_rightRows.map Grid.ofRows
private theorem box12133_4_gram27_right_eq : splitChild? row12133Orientation.signs box12133_4_gram27_run0 0 0 1 10 (88303735957384) true = box12133_4_gram27_right := by decide +kernel

private def box12133_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram27_left.bind (run row12133Orientation.signs 4 0x42a06420a081a841))).map Grid.toRows)
private def box12133_4_gram28_run0 : Option (Grid 12) := box12133_4_gram28_run0Rows.map Grid.ofRows
private theorem box12133_4_gram28_run0_eq : (box12133_4_gram27_left.bind (run row12133Orientation.signs 4 0x42a06420a081a841)) = box12133_4_gram28_run0 := by decide +kernel

private theorem box12133_4_gram28_run : box12133_4_gram27_left.bind (run row12133Orientation.signs 4 0x42a06420a081a841) = box12133_4_gram28_run0 :=
  box12133_4_gram28_run0_eq

private def box12133_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram28_run0 0 0 1 8 (45390111607061) false).map Grid.toRows)
private def box12133_4_gram28_left : Option (Grid 12) := box12133_4_gram28_leftRows.map Grid.ofRows
private theorem box12133_4_gram28_left_eq : splitChild? row12133Orientation.signs box12133_4_gram28_run0 0 0 1 8 (45390111607061) false = box12133_4_gram28_left := by decide +kernel

private def box12133_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram28_run0 0 0 1 8 (45390111607061) true).map Grid.toRows)
private def box12133_4_gram28_right : Option (Grid 12) := box12133_4_gram28_rightRows.map Grid.ofRows
private theorem box12133_4_gram28_right_eq : splitChild? row12133Orientation.signs box12133_4_gram28_run0 0 0 1 8 (45390111607061) true = box12133_4_gram28_right := by decide +kernel

private def box12133_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram28_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731))).map Grid.toRows)
private def box12133_4_gram29_run0 : Option (Grid 12) := box12133_4_gram29_run0Rows.map Grid.ofRows
private theorem box12133_4_gram29_run0_eq : (box12133_4_gram28_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731)) = box12133_4_gram29_run0 := by decide +kernel

private theorem box12133_4_gram29_run : box12133_4_gram28_left.bind (run row12133Orientation.signs 6 0x87a1a871a840408180418731) = box12133_4_gram29_run0 :=
  box12133_4_gram29_run0_eq

def box12133_4_gram29 : Tree 12 := .close 6 0x87a1a871a840408180418731
private theorem box12133_4_gram29_checked : box12133_4_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram29_run (by decide +kernel)

private def box12133_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram28_right.bind (run row12133Orientation.signs 31 0x31b0b180b340b140b430b062b2a12130ba85a2856084ba818671b580824032406420612043104210b19882a59184b08460844081a8718671a84187318031))).map Grid.toRows)
private def box12133_4_gram30_run0 : Option (Grid 12) := box12133_4_gram30_run0Rows.map Grid.ofRows
private theorem box12133_4_gram30_run0_eq : (box12133_4_gram28_right.bind (run row12133Orientation.signs 31 0x31b0b180b340b140b430b062b2a12130ba85a2856084ba818671b580824032406420612043104210b19882a59184b08460844081a8718671a84187318031)) = box12133_4_gram30_run0 := by decide +kernel

private theorem box12133_4_gram30_run : box12133_4_gram28_right.bind (run row12133Orientation.signs 31 0x31b0b180b340b140b430b062b2a12130ba85a2856084ba818671b580824032406420612043104210b19882a59184b08460844081a8718671a84187318031) = box12133_4_gram30_run0 :=
  box12133_4_gram30_run0_eq

def box12133_4_gram30 : Tree 12 := .close 31 0x31b0b180b340b140b430b062b2a12130ba85a2856084ba818671b580824032406420612043104210b19882a59184b08460844081a8718671a84187318031
private theorem box12133_4_gram30_checked : box12133_4_gram30.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram30_run (by decide +kernel)

def box12133_4_gram28 : Tree 12 := .split 4 0x42a06420a081a841 1 8 (45390111607061) box12133_4_gram29 box12133_4_gram30
private theorem box12133_4_gram28_checked : box12133_4_gram28.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram28_run box12133_4_gram28_left_eq box12133_4_gram28_right_eq box12133_4_gram29_checked box12133_4_gram30_checked

private def box12133_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram27_right.bind (run row12133Orientation.signs 2 0x42a0a041))).map Grid.toRows)
private def box12133_4_gram31_run0 : Option (Grid 12) := box12133_4_gram31_run0Rows.map Grid.ofRows
private theorem box12133_4_gram31_run0_eq : (box12133_4_gram27_right.bind (run row12133Orientation.signs 2 0x42a0a041)) = box12133_4_gram31_run0 := by decide +kernel

private theorem box12133_4_gram31_run : box12133_4_gram27_right.bind (run row12133Orientation.signs 2 0x42a0a041) = box12133_4_gram31_run0 :=
  box12133_4_gram31_run0_eq

private def box12133_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram31_run0 0 0 1 8 (45390111607061) false).map Grid.toRows)
private def box12133_4_gram31_left : Option (Grid 12) := box12133_4_gram31_leftRows.map Grid.ofRows
private theorem box12133_4_gram31_left_eq : splitChild? row12133Orientation.signs box12133_4_gram31_run0 0 0 1 8 (45390111607061) false = box12133_4_gram31_left := by decide +kernel

private def box12133_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram31_run0 0 0 1 8 (45390111607061) true).map Grid.toRows)
private def box12133_4_gram31_right : Option (Grid 12) := box12133_4_gram31_rightRows.map Grid.ofRows
private theorem box12133_4_gram31_right_eq : splitChild? row12133Orientation.signs box12133_4_gram31_run0 0 0 1 8 (45390111607061) true = box12133_4_gram31_right := by decide +kernel

private def box12133_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram31_left.bind (run row12133Orientation.signs 16 0xb062b27121303210608421a06420b084b783b183a08140818671a84180418731))).map Grid.toRows)
private def box12133_4_gram32_run0 : Option (Grid 12) := box12133_4_gram32_run0Rows.map Grid.ofRows
private theorem box12133_4_gram32_run0_eq : (box12133_4_gram31_left.bind (run row12133Orientation.signs 16 0xb062b27121303210608421a06420b084b783b183a08140818671a84180418731)) = box12133_4_gram32_run0 := by decide +kernel

private theorem box12133_4_gram32_run : box12133_4_gram31_left.bind (run row12133Orientation.signs 16 0xb062b27121303210608421a06420b084b783b183a08140818671a84180418731) = box12133_4_gram32_run0 :=
  box12133_4_gram32_run0_eq

def box12133_4_gram32 : Tree 12 := .close 16 0xb062b27121303210608421a06420b084b783b183a08140818671a84180418731
private theorem box12133_4_gram32_checked : box12133_4_gram32.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram32_run (by decide +kernel)

private def box12133_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram31_right.bind (run row12133Orientation.signs 32 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1867142a0ba40a84082403240213064206120ba85a2856084ba81a04142a0b580a84082403240642043104210b1989184b0844381a08140818671a84187318031))).map Grid.toRows)
private def box12133_4_gram33_run0 : Option (Grid 12) := box12133_4_gram33_run0Rows.map Grid.ofRows
private theorem box12133_4_gram33_run0_eq : (box12133_4_gram31_right.bind (run row12133Orientation.signs 32 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1867142a0ba40a84082403240213064206120ba85a2856084ba81a04142a0b580a84082403240642043104210b1989184b0844381a08140818671a84187318031)) = box12133_4_gram33_run0 := by decide +kernel

private def box12133_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram33_run0.bind (run row12133Orientation.signs 27 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1))).map Grid.toRows)
private def box12133_4_gram33_run32 : Option (Grid 12) := box12133_4_gram33_run32Rows.map Grid.ofRows
private theorem box12133_4_gram33_run32_eq : (box12133_4_gram33_run0.bind (run row12133Orientation.signs 27 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1)) = box12133_4_gram33_run32 := by decide +kernel

private theorem box12133_4_gram33_run : box12133_4_gram31_right.bind (run row12133Orientation.signs 59 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1867142a0ba40a84082403240213064206120ba85a2856084ba81a04142a0b580a84082403240642043104210b1989184b0844381a08140818671a84187318031) = box12133_4_gram33_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1867142a0ba40a84082403240213064206120ba85a2856084ba81a04142a0b580a84082403240642043104210b1989184b0844381a08140818671a84187318031 box12133_4_gram33_run0_eq (box12133_4_gram33_run32_eq)

def box12133_4_gram33 : Tree 12 := .close 59 0x841080b440b3b062b2a121b0b480ba40b3402130a2856084b062b2a18671ba40824032402130642061204210ba85a2856084b062b2a1867142a0ba40a84082403240213064206120ba85a2856084ba81a04142a0b580a84082403240642043104210b1989184b0844381a08140818671a84187318031
private theorem box12133_4_gram33_checked : box12133_4_gram33.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram33_run (by decide +kernel)

def box12133_4_gram31 : Tree 12 := .split 2 0x42a0a041 1 8 (45390111607061) box12133_4_gram32 box12133_4_gram33
private theorem box12133_4_gram31_checked : box12133_4_gram31.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram31_run box12133_4_gram31_left_eq box12133_4_gram31_right_eq box12133_4_gram32_checked box12133_4_gram33_checked

def box12133_4_gram27 : Tree 12 := .split 5 0xa081a0414210b4984081 1 10 (88303735957384) box12133_4_gram28 box12133_4_gram31
private theorem box12133_4_gram27_checked : box12133_4_gram27.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram27_run box12133_4_gram27_left_eq box12133_4_gram27_right_eq box12133_4_gram28_checked box12133_4_gram31_checked

private def box12133_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram26_right.bind (run row12133Orientation.signs 29 0xb062b08460848671b2718041873140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a0814081a8418041))).map Grid.toRows)
private def box12133_4_gram34_run0 : Option (Grid 12) := box12133_4_gram34_run0Rows.map Grid.ofRows
private theorem box12133_4_gram34_run0_eq : (box12133_4_gram26_right.bind (run row12133Orientation.signs 29 0xb062b08460848671b2718041873140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a0814081a8418041)) = box12133_4_gram34_run0 := by decide +kernel

private theorem box12133_4_gram34_run : box12133_4_gram26_right.bind (run row12133Orientation.signs 29 0xb062b08460848671b2718041873140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a0814081a8418041) = box12133_4_gram34_run0 :=
  box12133_4_gram34_run0_eq

def box12133_4_gram34 : Tree 12 := .close 29 0xb062b08460848671b2718041873140316120431064a771b361b37483b243b731403142a04310421064b9b498b19891844381a0814081a8418041
private theorem box12133_4_gram34_checked : box12133_4_gram34.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram34_run (by decide +kernel)

def box12133_4_gram26 : Tree 12 := .split 5 0x96b88671a04161838731 4 8 (56947844126972) box12133_4_gram27 box12133_4_gram34
private theorem box12133_4_gram26_checked : box12133_4_gram26.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram26_run box12133_4_gram26_left_eq box12133_4_gram26_right_eq box12133_4_gram27_checked box12133_4_gram34_checked

private def box12133_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram25_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_4_gram35_run0 : Option (Grid 12) := box12133_4_gram35_run0Rows.map Grid.ofRows
private theorem box12133_4_gram35_run0_eq : (box12133_4_gram25_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_4_gram35_run0 := by decide +kernel

private theorem box12133_4_gram35_run : box12133_4_gram25_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_4_gram35_run0 :=
  box12133_4_gram35_run0_eq

private def box12133_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram35_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram35_left : Option (Grid 12) := box12133_4_gram35_leftRows.map Grid.ofRows
private theorem box12133_4_gram35_left_eq : splitChild? row12133Orientation.signs box12133_4_gram35_run0 0 0 4 8 (56947844126972) false = box12133_4_gram35_left := by decide +kernel

private def box12133_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram35_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram35_right : Option (Grid 12) := box12133_4_gram35_rightRows.map Grid.ofRows
private theorem box12133_4_gram35_right_eq : splitChild? row12133Orientation.signs box12133_4_gram35_run0 0 0 4 8 (56947844126972) true = box12133_4_gram35_right := by decide +kernel

private def box12133_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram35_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_4_gram36_run0 : Option (Grid 12) := box12133_4_gram36_run0Rows.map Grid.ofRows
private theorem box12133_4_gram36_run0_eq : (box12133_4_gram35_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_4_gram36_run0 := by decide +kernel

private theorem box12133_4_gram36_run : box12133_4_gram35_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_4_gram36_run0 :=
  box12133_4_gram36_run0_eq

private def box12133_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram36_left : Option (Grid 12) := box12133_4_gram36_leftRows.map Grid.ofRows
private theorem box12133_4_gram36_left_eq : splitChild? row12133Orientation.signs box12133_4_gram36_run0 0 0 1 10 (88303735957384) false = box12133_4_gram36_left := by decide +kernel

private def box12133_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram36_right : Option (Grid 12) := box12133_4_gram36_rightRows.map Grid.ofRows
private theorem box12133_4_gram36_right_eq : splitChild? row12133Orientation.signs box12133_4_gram36_run0 0 0 1 10 (88303735957384) true = box12133_4_gram36_right := by decide +kernel

private theorem box12133_4_gram37_run : box12133_4_gram36_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram36_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram36_left

private def box12133_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_left 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram37_left : Option (Grid 12) := box12133_4_gram37_leftRows.map Grid.ofRows
private theorem box12133_4_gram37_left_eq : splitChild? row12133Orientation.signs box12133_4_gram36_left 0 0 1 8 (91174383340237) false = box12133_4_gram37_left := by decide +kernel

private def box12133_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_left 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram37_right : Option (Grid 12) := box12133_4_gram37_rightRows.map Grid.ofRows
private theorem box12133_4_gram37_right_eq : splitChild? row12133Orientation.signs box12133_4_gram36_left 0 0 1 8 (91174383340237) true = box12133_4_gram37_right := by decide +kernel

private def box12133_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram37_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031))).map Grid.toRows)
private def box12133_4_gram38_run0 : Option (Grid 12) := box12133_4_gram38_run0Rows.map Grid.ofRows
private theorem box12133_4_gram38_run0_eq : (box12133_4_gram37_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031)) = box12133_4_gram38_run0 := by decide +kernel

private theorem box12133_4_gram38_run : box12133_4_gram37_left.bind (run row12133Orientation.signs 11 0x3240421021303240421042a1b580b084438140818031) = box12133_4_gram38_run0 :=
  box12133_4_gram38_run0_eq

private def box12133_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram38_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram38_left : Option (Grid 12) := box12133_4_gram38_leftRows.map Grid.ofRows
private theorem box12133_4_gram38_left_eq : splitChild? row12133Orientation.signs box12133_4_gram38_run0 0 0 4 8 (37426392027441) false = box12133_4_gram38_left := by decide +kernel

private def box12133_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram38_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram38_right : Option (Grid 12) := box12133_4_gram38_rightRows.map Grid.ofRows
private theorem box12133_4_gram38_right_eq : splitChild? row12133Orientation.signs box12133_4_gram38_run0 0 0 4 8 (37426392027441) true = box12133_4_gram38_right := by decide +kernel

private def box12133_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram38_left.bind (run row12133Orientation.signs 24 0xb43242a1324021404320421042b8b2a12130a2858240324042a554b8ba85ba81b580b184b084b498b19882a54381a841))).map Grid.toRows)
private def box12133_4_gram39_run0 : Option (Grid 12) := box12133_4_gram39_run0Rows.map Grid.ofRows
private theorem box12133_4_gram39_run0_eq : (box12133_4_gram38_left.bind (run row12133Orientation.signs 24 0xb43242a1324021404320421042b8b2a12130a2858240324042a554b8ba85ba81b580b184b084b498b19882a54381a841)) = box12133_4_gram39_run0 := by decide +kernel

private theorem box12133_4_gram39_run : box12133_4_gram38_left.bind (run row12133Orientation.signs 24 0xb43242a1324021404320421042b8b2a12130a2858240324042a554b8ba85ba81b580b184b084b498b19882a54381a841) = box12133_4_gram39_run0 :=
  box12133_4_gram39_run0_eq

def box12133_4_gram39 : Tree 12 := .close 24 0xb43242a1324021404320421042b8b2a12130a2858240324042a554b8ba85ba81b580b184b084b498b19882a54381a841
private theorem box12133_4_gram39_checked : box12133_4_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram39_run (by decide +kernel)

private def box12133_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram38_right.bind (run row12133Orientation.signs 17 0x42b8b27682a5a2b172b1b7a1b2a1ba81b731b498b198ba85a2859184a84182402130))).map Grid.toRows)
private def box12133_4_gram40_run0 : Option (Grid 12) := box12133_4_gram40_run0Rows.map Grid.ofRows
private theorem box12133_4_gram40_run0_eq : (box12133_4_gram38_right.bind (run row12133Orientation.signs 17 0x42b8b27682a5a2b172b1b7a1b2a1ba81b731b498b198ba85a2859184a84182402130)) = box12133_4_gram40_run0 := by decide +kernel

private theorem box12133_4_gram40_run : box12133_4_gram38_right.bind (run row12133Orientation.signs 17 0x42b8b27682a5a2b172b1b7a1b2a1ba81b731b498b198ba85a2859184a84182402130) = box12133_4_gram40_run0 :=
  box12133_4_gram40_run0_eq

def box12133_4_gram40 : Tree 12 := .close 17 0x42b8b27682a5a2b172b1b7a1b2a1ba81b731b498b198ba85a2859184a84182402130
private theorem box12133_4_gram40_checked : box12133_4_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram40_run (by decide +kernel)

def box12133_4_gram38 : Tree 12 := .split 11 0x3240421021303240421042a1b580b084438140818031 4 8 (37426392027441) box12133_4_gram39 box12133_4_gram40
private theorem box12133_4_gram38_checked : box12133_4_gram38.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram38_run box12133_4_gram38_left_eq box12133_4_gram38_right_eq box12133_4_gram39_checked box12133_4_gram40_checked

private def box12133_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram37_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_4_gram41_run0 : Option (Grid 12) := box12133_4_gram41_run0Rows.map Grid.ofRows
private theorem box12133_4_gram41_run0_eq : (box12133_4_gram37_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_4_gram41_run0 := by decide +kernel

private theorem box12133_4_gram41_run : box12133_4_gram37_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_4_gram41_run0 :=
  box12133_4_gram41_run0_eq

private def box12133_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram41_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram41_left : Option (Grid 12) := box12133_4_gram41_leftRows.map Grid.ofRows
private theorem box12133_4_gram41_left_eq : splitChild? row12133Orientation.signs box12133_4_gram41_run0 0 0 4 8 (37426392027441) false = box12133_4_gram41_left := by decide +kernel

private def box12133_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram41_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram41_right : Option (Grid 12) := box12133_4_gram41_rightRows.map Grid.ofRows
private theorem box12133_4_gram41_right_eq : splitChild? row12133Orientation.signs box12133_4_gram41_run0 0 0 4 8 (37426392027441) true = box12133_4_gram41_right := by decide +kernel

private def box12133_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram41_left.bind (run row12133Orientation.signs 17 0x21303240421042a554b8ba85b580b08490819031b498b1989384918480434381a841))).map Grid.toRows)
private def box12133_4_gram42_run0 : Option (Grid 12) := box12133_4_gram42_run0Rows.map Grid.ofRows
private theorem box12133_4_gram42_run0_eq : (box12133_4_gram41_left.bind (run row12133Orientation.signs 17 0x21303240421042a554b8ba85b580b08490819031b498b1989384918480434381a841)) = box12133_4_gram42_run0 := by decide +kernel

private theorem box12133_4_gram42_run : box12133_4_gram41_left.bind (run row12133Orientation.signs 17 0x21303240421042a554b8ba85b580b08490819031b498b1989384918480434381a841) = box12133_4_gram42_run0 :=
  box12133_4_gram42_run0_eq

private def box12133_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram42_run0 0 0 1 10 (76570603285805) false).map Grid.toRows)
private def box12133_4_gram42_left : Option (Grid 12) := box12133_4_gram42_leftRows.map Grid.ofRows
private theorem box12133_4_gram42_left_eq : splitChild? row12133Orientation.signs box12133_4_gram42_run0 0 0 1 10 (76570603285805) false = box12133_4_gram42_left := by decide +kernel

private def box12133_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram42_run0 0 0 1 10 (76570603285805) true).map Grid.toRows)
private def box12133_4_gram42_right : Option (Grid 12) := box12133_4_gram42_rightRows.map Grid.ofRows
private theorem box12133_4_gram42_right_eq : splitChild? row12133Orientation.signs box12133_4_gram42_run0 0 0 1 10 (76570603285805) true = box12133_4_gram42_right := by decide +kernel

private def box12133_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram42_left.bind (run row12133Orientation.signs 26 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a142a12130321021baa2859280824082a542a1ba81a941a8414210))).map Grid.toRows)
private def box12133_4_gram43_run0 : Option (Grid 12) := box12133_4_gram43_run0Rows.map Grid.ofRows
private theorem box12133_4_gram43_run0_eq : (box12133_4_gram42_left.bind (run row12133Orientation.signs 26 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a142a12130321021baa2859280824082a542a1ba81a941a8414210)) = box12133_4_gram43_run0 := by decide +kernel

private theorem box12133_4_gram43_run : box12133_4_gram42_left.bind (run row12133Orientation.signs 26 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a142a12130321021baa2859280824082a542a1ba81a941a8414210) = box12133_4_gram43_run0 :=
  box12133_4_gram43_run0_eq

def box12133_4_gram43 : Tree 12 := .close 26 0xb13232b1b3212130321021a992b88295a2858243b1a2b2a192a142a12130321021baa2859280824082a542a1ba81a941a8414210
private theorem box12133_4_gram43_checked : box12133_4_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram43_run (by decide +kernel)

private def box12133_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram42_right.bind (run row12133Orientation.signs 32 0xb3212130321021b3b1a2b2a12130321021a992b8a295829592a12130321021ba92b8a285b2a1824042a5a2858240421054b8ba85b580a84050a982a5a285ba81a081a941a841a041))).map Grid.toRows)
private def box12133_4_gram44_run0 : Option (Grid 12) := box12133_4_gram44_run0Rows.map Grid.ofRows
private theorem box12133_4_gram44_run0_eq : (box12133_4_gram42_right.bind (run row12133Orientation.signs 32 0xb3212130321021b3b1a2b2a12130321021a992b8a295829592a12130321021ba92b8a285b2a1824042a5a2858240421054b8ba85b580a84050a982a5a285ba81a081a941a841a041)) = box12133_4_gram44_run0 := by decide +kernel

private def box12133_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram44_run0.bind (run row12133Orientation.signs 4 0xb3212130321021b3))).map Grid.toRows)
private def box12133_4_gram44_run32 : Option (Grid 12) := box12133_4_gram44_run32Rows.map Grid.ofRows
private theorem box12133_4_gram44_run32_eq : (box12133_4_gram44_run0.bind (run row12133Orientation.signs 4 0xb3212130321021b3)) = box12133_4_gram44_run32 := by decide +kernel

private theorem box12133_4_gram44_run : box12133_4_gram42_right.bind (run row12133Orientation.signs 36 0xb3212130321021b3b1a2b2a12130321021a992b8a295829592a12130321021ba92b8a285b2a1824042a5a2858240421054b8ba85b580a84050a982a5a285ba81a081a941a841a041) = box12133_4_gram44_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb3212130321021b3b1a2b2a12130321021a992b8a295829592a12130321021ba92b8a285b2a1824042a5a2858240421054b8ba85b580a84050a982a5a285ba81a081a941a841a041 box12133_4_gram44_run0_eq (box12133_4_gram44_run32_eq)

def box12133_4_gram44 : Tree 12 := .close 36 0xb3212130321021b3b1a2b2a12130321021a992b8a295829592a12130321021ba92b8a285b2a1824042a5a2858240421054b8ba85b580a84050a982a5a285ba81a081a941a841a041
private theorem box12133_4_gram44_checked : box12133_4_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram44_run (by decide +kernel)

def box12133_4_gram42 : Tree 12 := .split 17 0x21303240421042a554b8ba85b580b08490819031b498b1989384918480434381a841 1 10 (76570603285805) box12133_4_gram43 box12133_4_gram44
private theorem box12133_4_gram42_checked : box12133_4_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram42_run box12133_4_gram42_left_eq box12133_4_gram42_right_eq box12133_4_gram43_checked box12133_4_gram44_checked

private def box12133_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram41_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5ba41421054b8b498b1989184b084ba814081a841))).map Grid.toRows)
private def box12133_4_gram45_run0 : Option (Grid 12) := box12133_4_gram45_run0Rows.map Grid.ofRows
private theorem box12133_4_gram45_run0_eq : (box12133_4_gram41_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5ba41421054b8b498b1989184b084ba814081a841)) = box12133_4_gram45_run0 := by decide +kernel

private theorem box12133_4_gram45_run : box12133_4_gram41_right.bind (run row12133Orientation.signs 19 0x312021baba85a285ba71b731b580824042a5ba41421054b8b498b1989184b084ba814081a841) = box12133_4_gram45_run0 :=
  box12133_4_gram45_run0_eq

def box12133_4_gram45 : Tree 12 := .close 19 0x312021baba85a285ba71b731b580824042a5ba41421054b8b498b1989184b084ba814081a841
private theorem box12133_4_gram45_checked : box12133_4_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram45_run (by decide +kernel)

def box12133_4_gram41 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (37426392027441) box12133_4_gram42 box12133_4_gram45
private theorem box12133_4_gram41_checked : box12133_4_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram41_run box12133_4_gram41_left_eq box12133_4_gram41_right_eq box12133_4_gram42_checked box12133_4_gram45_checked

def box12133_4_gram37 : Tree 12 := .split 0 0x0 1 8 (91174383340237) box12133_4_gram38 box12133_4_gram41
private theorem box12133_4_gram37_checked : box12133_4_gram37.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram37_run box12133_4_gram37_left_eq box12133_4_gram37_right_eq box12133_4_gram38_checked box12133_4_gram41_checked

private theorem box12133_4_gram46_run : box12133_4_gram36_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram36_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram36_right

private def box12133_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_right 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram46_left : Option (Grid 12) := box12133_4_gram46_leftRows.map Grid.ofRows
private theorem box12133_4_gram46_left_eq : splitChild? row12133Orientation.signs box12133_4_gram36_right 0 0 1 8 (91174383340237) false = box12133_4_gram46_left := by decide +kernel

private def box12133_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram36_right 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram46_right : Option (Grid 12) := box12133_4_gram46_rightRows.map Grid.ofRows
private theorem box12133_4_gram46_right_eq : splitChild? row12133Orientation.signs box12133_4_gram36_right 0 0 1 8 (91174383340237) true = box12133_4_gram46_right := by decide +kernel

private def box12133_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram46_left.bind (run row12133Orientation.signs 8 0x42a0a041b5804210b198b08440818031))).map Grid.toRows)
private def box12133_4_gram47_run0 : Option (Grid 12) := box12133_4_gram47_run0Rows.map Grid.ofRows
private theorem box12133_4_gram47_run0_eq : (box12133_4_gram46_left.bind (run row12133Orientation.signs 8 0x42a0a041b5804210b198b08440818031)) = box12133_4_gram47_run0 := by decide +kernel

private theorem box12133_4_gram47_run : box12133_4_gram46_left.bind (run row12133Orientation.signs 8 0x42a0a041b5804210b198b08440818031) = box12133_4_gram47_run0 :=
  box12133_4_gram47_run0_eq

private def box12133_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram47_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram47_left : Option (Grid 12) := box12133_4_gram47_leftRows.map Grid.ofRows
private theorem box12133_4_gram47_left_eq : splitChild? row12133Orientation.signs box12133_4_gram47_run0 0 0 4 8 (37426392027441) false = box12133_4_gram47_left := by decide +kernel

private def box12133_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram47_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram47_right : Option (Grid 12) := box12133_4_gram47_rightRows.map Grid.ofRows
private theorem box12133_4_gram47_right_eq : splitChild? row12133Orientation.signs box12133_4_gram47_run0 0 0 4 8 (37426392027441) true = box12133_4_gram47_right := by decide +kernel

private def box12133_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram47_left.bind (run row12133Orientation.signs 28 0xb43242a132402140213042b8a285b2a182403240213042a5a2858240324054b842a5ba85ba81b58054b8b184b084b49882a54381a841a840))).map Grid.toRows)
private def box12133_4_gram48_run0 : Option (Grid 12) := box12133_4_gram48_run0Rows.map Grid.ofRows
private theorem box12133_4_gram48_run0_eq : (box12133_4_gram47_left.bind (run row12133Orientation.signs 28 0xb43242a132402140213042b8a285b2a182403240213042a5a2858240324054b842a5ba85ba81b58054b8b184b084b49882a54381a841a840)) = box12133_4_gram48_run0 := by decide +kernel

private theorem box12133_4_gram48_run : box12133_4_gram47_left.bind (run row12133Orientation.signs 28 0xb43242a132402140213042b8a285b2a182403240213042a5a2858240324054b842a5ba85ba81b58054b8b184b084b49882a54381a841a840) = box12133_4_gram48_run0 :=
  box12133_4_gram48_run0_eq

def box12133_4_gram48 : Tree 12 := .close 28 0xb43242a132402140213042b8a285b2a182403240213042a5a2858240324054b842a5ba85ba81b58054b8b184b084b49882a54381a841a840
private theorem box12133_4_gram48_checked : box12133_4_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram48_run (by decide +kernel)

private def box12133_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram47_right.bind (run row12133Orientation.signs 32 0xb052b2a1ba21b580b280ba408240213050a9509842a5ba85a28532b4b384b184b08490849081a941a041903142a0b580a8408240421054b8b4989184b084ba814381a0814081a841a840))).map Grid.toRows)
private def box12133_4_gram49_run0 : Option (Grid 12) := box12133_4_gram49_run0Rows.map Grid.ofRows
private theorem box12133_4_gram49_run0_eq : (box12133_4_gram47_right.bind (run row12133Orientation.signs 32 0xb052b2a1ba21b580b280ba408240213050a9509842a5ba85a28532b4b384b184b08490849081a941a041903142a0b580a8408240421054b8b4989184b084ba814381a0814081a841a840)) = box12133_4_gram49_run0 := by decide +kernel

private def box12133_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram49_run0.bind (run row12133Orientation.signs 5 0xb052b2a1ba21b580b280))).map Grid.toRows)
private def box12133_4_gram49_run32 : Option (Grid 12) := box12133_4_gram49_run32Rows.map Grid.ofRows
private theorem box12133_4_gram49_run32_eq : (box12133_4_gram49_run0.bind (run row12133Orientation.signs 5 0xb052b2a1ba21b580b280)) = box12133_4_gram49_run32 := by decide +kernel

private theorem box12133_4_gram49_run : box12133_4_gram47_right.bind (run row12133Orientation.signs 37 0xb052b2a1ba21b580b280ba408240213050a9509842a5ba85a28532b4b384b184b08490849081a941a041903142a0b580a8408240421054b8b4989184b084ba814381a0814081a841a840) = box12133_4_gram49_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb052b2a1ba21b580b280ba408240213050a9509842a5ba85a28532b4b384b184b08490849081a941a041903142a0b580a8408240421054b8b4989184b084ba814381a0814081a841a840 box12133_4_gram49_run0_eq (box12133_4_gram49_run32_eq)

def box12133_4_gram49 : Tree 12 := .close 37 0xb052b2a1ba21b580b280ba408240213050a9509842a5ba85a28532b4b384b184b08490849081a941a041903142a0b580a8408240421054b8b4989184b084ba814381a0814081a841a840
private theorem box12133_4_gram49_checked : box12133_4_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram49_run (by decide +kernel)

def box12133_4_gram47 : Tree 12 := .split 8 0x42a0a041b5804210b198b08440818031 4 8 (37426392027441) box12133_4_gram48 box12133_4_gram49
private theorem box12133_4_gram47_checked : box12133_4_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram47_run box12133_4_gram47_left_eq box12133_4_gram47_right_eq box12133_4_gram48_checked box12133_4_gram49_checked

private def box12133_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram46_right.bind (run row12133Orientation.signs 7 0xa041b580b198b043438140818031))).map Grid.toRows)
private def box12133_4_gram50_run0 : Option (Grid 12) := box12133_4_gram50_run0Rows.map Grid.ofRows
private theorem box12133_4_gram50_run0_eq : (box12133_4_gram46_right.bind (run row12133Orientation.signs 7 0xa041b580b198b043438140818031)) = box12133_4_gram50_run0 := by decide +kernel

private theorem box12133_4_gram50_run : box12133_4_gram46_right.bind (run row12133Orientation.signs 7 0xa041b580b198b043438140818031) = box12133_4_gram50_run0 :=
  box12133_4_gram50_run0_eq

private def box12133_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram50_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram50_left : Option (Grid 12) := box12133_4_gram50_leftRows.map Grid.ofRows
private theorem box12133_4_gram50_left_eq : splitChild? row12133Orientation.signs box12133_4_gram50_run0 0 0 4 8 (37426392027441) false = box12133_4_gram50_left := by decide +kernel

private def box12133_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram50_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram50_right : Option (Grid 12) := box12133_4_gram50_rightRows.map Grid.ofRows
private theorem box12133_4_gram50_right_eq : splitChild? row12133Orientation.signs box12133_4_gram50_run0 0 0 4 8 (37426392027441) true = box12133_4_gram50_right := by decide +kernel

private def box12133_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram50_left.bind (run row12133Orientation.signs 24 0x21303240421042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a593849184908480434381a841))).map Grid.toRows)
private def box12133_4_gram51_run0 : Option (Grid 12) := box12133_4_gram51_run0Rows.map Grid.ofRows
private theorem box12133_4_gram51_run0_eq : (box12133_4_gram50_left.bind (run row12133Orientation.signs 24 0x21303240421042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a593849184908480434381a841)) = box12133_4_gram51_run0 := by decide +kernel

private theorem box12133_4_gram51_run : box12133_4_gram50_left.bind (run row12133Orientation.signs 24 0x21303240421042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a593849184908480434381a841) = box12133_4_gram51_run0 :=
  box12133_4_gram51_run0_eq

private def box12133_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram51_run0 0 0 1 10 (100036868628963) false).map Grid.toRows)
private def box12133_4_gram51_left : Option (Grid 12) := box12133_4_gram51_leftRows.map Grid.ofRows
private theorem box12133_4_gram51_left_eq : splitChild? row12133Orientation.signs box12133_4_gram51_run0 0 0 1 10 (100036868628963) false = box12133_4_gram51_left := by decide +kernel

private def box12133_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram51_run0 0 0 1 10 (100036868628963) true).map Grid.toRows)
private def box12133_4_gram51_right : Option (Grid 12) := box12133_4_gram51_rightRows.map Grid.ofRows
private theorem box12133_4_gram51_right_eq : splitChild? row12133Orientation.signs box12133_4_gram51_run0 0 0 1 10 (100036868628963) true = box12133_4_gram51_right := by decide +kernel

private def box12133_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram51_left.bind (run row12133Orientation.signs 17 0x312032b421b3b1a2b2a142a142a02130321021baa285ba81a081a841a04182404210))).map Grid.toRows)
private def box12133_4_gram52_run0 : Option (Grid 12) := box12133_4_gram52_run0Rows.map Grid.ofRows
private theorem box12133_4_gram52_run0_eq : (box12133_4_gram51_left.bind (run row12133Orientation.signs 17 0x312032b421b3b1a2b2a142a142a02130321021baa285ba81a081a841a04182404210)) = box12133_4_gram52_run0 := by decide +kernel

private theorem box12133_4_gram52_run : box12133_4_gram51_left.bind (run row12133Orientation.signs 17 0x312032b421b3b1a2b2a142a142a02130321021baa285ba81a081a841a04182404210) = box12133_4_gram52_run0 :=
  box12133_4_gram52_run0_eq

def box12133_4_gram52 : Tree 12 := .close 17 0x312032b421b3b1a2b2a142a142a02130321021baa285ba81a081a841a04182404210
private theorem box12133_4_gram52_checked : box12133_4_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram52_run (by decide +kernel)

private def box12133_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram51_right.bind (run row12133Orientation.signs 16 0x43b2b432b2a142a142a02130321021bab198a28591a4ba81a081a84182404210))).map Grid.toRows)
private def box12133_4_gram53_run0 : Option (Grid 12) := box12133_4_gram53_run0Rows.map Grid.ofRows
private theorem box12133_4_gram53_run0_eq : (box12133_4_gram51_right.bind (run row12133Orientation.signs 16 0x43b2b432b2a142a142a02130321021bab198a28591a4ba81a081a84182404210)) = box12133_4_gram53_run0 := by decide +kernel

private theorem box12133_4_gram53_run : box12133_4_gram51_right.bind (run row12133Orientation.signs 16 0x43b2b432b2a142a142a02130321021bab198a28591a4ba81a081a84182404210) = box12133_4_gram53_run0 :=
  box12133_4_gram53_run0_eq

def box12133_4_gram53 : Tree 12 := .close 16 0x43b2b432b2a142a142a02130321021bab198a28591a4ba81a081a84182404210
private theorem box12133_4_gram53_checked : box12133_4_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram53_run (by decide +kernel)

def box12133_4_gram51 : Tree 12 := .split 24 0x21303240421042a554b8ba85b580a84050a9b084a0819081a9419031b498b398b19882a593849184908480434381a841 1 10 (100036868628963) box12133_4_gram52 box12133_4_gram53
private theorem box12133_4_gram51_checked : box12133_4_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram51_run box12133_4_gram51_left_eq box12133_4_gram51_right_eq box12133_4_gram52_checked box12133_4_gram53_checked

private def box12133_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram50_right.bind (run row12133Orientation.signs 27 0xb062b2a1a25151a960a9a6b7ba8551a4b08490845183ba41a941a041b7319031b58054b8b4985398b19893849184b084ba814081a841))).map Grid.toRows)
private def box12133_4_gram54_run0 : Option (Grid 12) := box12133_4_gram54_run0Rows.map Grid.ofRows
private theorem box12133_4_gram54_run0_eq : (box12133_4_gram50_right.bind (run row12133Orientation.signs 27 0xb062b2a1a25151a960a9a6b7ba8551a4b08490845183ba41a941a041b7319031b58054b8b4985398b19893849184b084ba814081a841)) = box12133_4_gram54_run0 := by decide +kernel

private theorem box12133_4_gram54_run : box12133_4_gram50_right.bind (run row12133Orientation.signs 27 0xb062b2a1a25151a960a9a6b7ba8551a4b08490845183ba41a941a041b7319031b58054b8b4985398b19893849184b084ba814081a841) = box12133_4_gram54_run0 :=
  box12133_4_gram54_run0_eq

def box12133_4_gram54 : Tree 12 := .close 27 0xb062b2a1a25151a960a9a6b7ba8551a4b08490845183ba41a941a041b7319031b58054b8b4985398b19893849184b084ba814081a841
private theorem box12133_4_gram54_checked : box12133_4_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram54_run (by decide +kernel)

def box12133_4_gram50 : Tree 12 := .split 7 0xa041b580b198b043438140818031 4 8 (37426392027441) box12133_4_gram51 box12133_4_gram54
private theorem box12133_4_gram50_checked : box12133_4_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram50_run box12133_4_gram50_left_eq box12133_4_gram50_right_eq box12133_4_gram51_checked box12133_4_gram54_checked

def box12133_4_gram46 : Tree 12 := .split 0 0x0 1 8 (91174383340237) box12133_4_gram47 box12133_4_gram50
private theorem box12133_4_gram46_checked : box12133_4_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram46_run box12133_4_gram46_left_eq box12133_4_gram46_right_eq box12133_4_gram47_checked box12133_4_gram50_checked

def box12133_4_gram36 : Tree 12 := .split 1 0xb498 1 10 (88303735957384) box12133_4_gram37 box12133_4_gram46
private theorem box12133_4_gram36_checked : box12133_4_gram36.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram36_run box12133_4_gram36_left_eq box12133_4_gram36_right_eq box12133_4_gram37_checked box12133_4_gram46_checked

private def box12133_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram35_right.bind (run row12133Orientation.signs 7 0x54b8b580b0849041b49891844081))).map Grid.toRows)
private def box12133_4_gram55_run0 : Option (Grid 12) := box12133_4_gram55_run0Rows.map Grid.ofRows
private theorem box12133_4_gram55_run0_eq : (box12133_4_gram35_right.bind (run row12133Orientation.signs 7 0x54b8b580b0849041b49891844081)) = box12133_4_gram55_run0 := by decide +kernel

private theorem box12133_4_gram55_run : box12133_4_gram35_right.bind (run row12133Orientation.signs 7 0x54b8b580b0849041b49891844081) = box12133_4_gram55_run0 :=
  box12133_4_gram55_run0_eq

private def box12133_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram55_run0 0 0 1 10 (88303735957384) false).map Grid.toRows)
private def box12133_4_gram55_left : Option (Grid 12) := box12133_4_gram55_leftRows.map Grid.ofRows
private theorem box12133_4_gram55_left_eq : splitChild? row12133Orientation.signs box12133_4_gram55_run0 0 0 1 10 (88303735957384) false = box12133_4_gram55_left := by decide +kernel

private def box12133_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram55_run0 0 0 1 10 (88303735957384) true).map Grid.toRows)
private def box12133_4_gram55_right : Option (Grid 12) := box12133_4_gram55_rightRows.map Grid.ofRows
private theorem box12133_4_gram55_right_eq : splitChild? row12133Orientation.signs box12133_4_gram55_run0 0 0 1 10 (88303735957384) true = box12133_4_gram55_right := by decide +kernel

private def box12133_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram55_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_4_gram56_run0 : Option (Grid 12) := box12133_4_gram56_run0Rows.map Grid.ofRows
private theorem box12133_4_gram56_run0_eq : (box12133_4_gram55_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_4_gram56_run0 := by decide +kernel

private theorem box12133_4_gram56_run : box12133_4_gram55_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_4_gram56_run0 :=
  box12133_4_gram56_run0_eq

private def box12133_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram56_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram56_left : Option (Grid 12) := box12133_4_gram56_leftRows.map Grid.ofRows
private theorem box12133_4_gram56_left_eq : splitChild? row12133Orientation.signs box12133_4_gram56_run0 0 0 1 8 (91174383340237) false = box12133_4_gram56_left := by decide +kernel

private def box12133_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram56_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram56_right : Option (Grid 12) := box12133_4_gram56_rightRows.map Grid.ofRows
private theorem box12133_4_gram56_right_eq : splitChild? row12133Orientation.signs box12133_4_gram56_run0 0 0 1 8 (91174383340237) true = box12133_4_gram56_right := by decide +kernel

private def box12133_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram56_left.bind (run row12133Orientation.signs 17 0xa072a2b172b1b2a1ba71b173b7a1b731ba40a210b198ba85ba849184a0814081a841))).map Grid.toRows)
private def box12133_4_gram57_run0 : Option (Grid 12) := box12133_4_gram57_run0Rows.map Grid.ofRows
private theorem box12133_4_gram57_run0_eq : (box12133_4_gram56_left.bind (run row12133Orientation.signs 17 0xa072a2b172b1b2a1ba71b173b7a1b731ba40a210b198ba85ba849184a0814081a841)) = box12133_4_gram57_run0 := by decide +kernel

private theorem box12133_4_gram57_run : box12133_4_gram56_left.bind (run row12133Orientation.signs 17 0xa072a2b172b1b2a1ba71b173b7a1b731ba40a210b198ba85ba849184a0814081a841) = box12133_4_gram57_run0 :=
  box12133_4_gram57_run0_eq

def box12133_4_gram57 : Tree 12 := .close 17 0xa072a2b172b1b2a1ba71b173b7a1b731ba40a210b198ba85ba849184a0814081a841
private theorem box12133_4_gram57_checked : box12133_4_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram57_run (by decide +kernel)

private def box12133_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram56_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b384b084438140818031))).map Grid.toRows)
private def box12133_4_gram58_run0 : Option (Grid 12) := box12133_4_gram58_run0Rows.map Grid.ofRows
private theorem box12133_4_gram58_run0_eq : (box12133_4_gram56_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b384b084438140818031)) = box12133_4_gram58_run0 := by decide +kernel

private theorem box12133_4_gram58_run : box12133_4_gram56_right.bind (run row12133Orientation.signs 11 0x40b8b06260b3b24332404210b384b084438140818031) = box12133_4_gram58_run0 :=
  box12133_4_gram58_run0_eq

def box12133_4_gram58 : Tree 12 := .close 11 0x40b8b06260b3b24332404210b384b084438140818031
private theorem box12133_4_gram58_checked : box12133_4_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram58_run (by decide +kernel)

def box12133_4_gram56 : Tree 12 := .split 2 0x42a1a041 1 8 (91174383340237) box12133_4_gram57 box12133_4_gram58
private theorem box12133_4_gram56_checked : box12133_4_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram56_run box12133_4_gram56_left_eq box12133_4_gram56_right_eq box12133_4_gram57_checked box12133_4_gram58_checked

private def box12133_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram55_right.bind (run row12133Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box12133_4_gram59_run0 : Option (Grid 12) := box12133_4_gram59_run0Rows.map Grid.ofRows
private theorem box12133_4_gram59_run0_eq : (box12133_4_gram55_right.bind (run row12133Orientation.signs 2 0x51a4a041)) = box12133_4_gram59_run0 := by decide +kernel

private theorem box12133_4_gram59_run : box12133_4_gram55_right.bind (run row12133Orientation.signs 2 0x51a4a041) = box12133_4_gram59_run0 :=
  box12133_4_gram59_run0_eq

private def box12133_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram59_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram59_left : Option (Grid 12) := box12133_4_gram59_leftRows.map Grid.ofRows
private theorem box12133_4_gram59_left_eq : splitChild? row12133Orientation.signs box12133_4_gram59_run0 0 0 1 8 (91174383340237) false = box12133_4_gram59_left := by decide +kernel

private def box12133_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram59_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram59_right : Option (Grid 12) := box12133_4_gram59_rightRows.map Grid.ofRows
private theorem box12133_4_gram59_right_eq : splitChild? row12133Orientation.signs box12133_4_gram59_run0 0 0 1 8 (91174383340237) true = box12133_4_gram59_right := by decide +kernel

private def box12133_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram59_left.bind (run row12133Orientation.signs 31 0xb07670b4b06274b1b7a1b271b280824074baba8560b3b5a1ba71b73142a05180ba40a8404210b19851985098ba85ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_4_gram60_run0 : Option (Grid 12) := box12133_4_gram60_run0Rows.map Grid.ofRows
private theorem box12133_4_gram60_run0_eq : (box12133_4_gram59_left.bind (run row12133Orientation.signs 31 0xb07670b4b06274b1b7a1b271b280824074baba8560b3b5a1ba71b73142a05180ba40a8404210b19851985098ba85ba849184b0849084a0814081a8418031)) = box12133_4_gram60_run0 := by decide +kernel

private theorem box12133_4_gram60_run : box12133_4_gram59_left.bind (run row12133Orientation.signs 31 0xb07670b4b06274b1b7a1b271b280824074baba8560b3b5a1ba71b73142a05180ba40a8404210b19851985098ba85ba849184b0849084a0814081a8418031) = box12133_4_gram60_run0 :=
  box12133_4_gram60_run0_eq

def box12133_4_gram60 : Tree 12 := .close 31 0xb07670b4b06274b1b7a1b271b280824074baba8560b3b5a1ba71b73142a05180ba40a8404210b19851985098ba85ba849184b0849084a0814081a8418031
private theorem box12133_4_gram60_checked : box12133_4_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram60_run (by decide +kernel)

private def box12133_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram59_right.bind (run row12133Orientation.signs 28 0xa2b1a25121b02150ba40b240b19842a5ba85918551a4b243b052425054b8b5985198a085b580958042105098b084908443814081a8418031))).map Grid.toRows)
private def box12133_4_gram61_run0 : Option (Grid 12) := box12133_4_gram61_run0Rows.map Grid.ofRows
private theorem box12133_4_gram61_run0_eq : (box12133_4_gram59_right.bind (run row12133Orientation.signs 28 0xa2b1a25121b02150ba40b240b19842a5ba85918551a4b243b052425054b8b5985198a085b580958042105098b084908443814081a8418031)) = box12133_4_gram61_run0 := by decide +kernel

private theorem box12133_4_gram61_run : box12133_4_gram59_right.bind (run row12133Orientation.signs 28 0xa2b1a25121b02150ba40b240b19842a5ba85918551a4b243b052425054b8b5985198a085b580958042105098b084908443814081a8418031) = box12133_4_gram61_run0 :=
  box12133_4_gram61_run0_eq

def box12133_4_gram61 : Tree 12 := .close 28 0xa2b1a25121b02150ba40b240b19842a5ba85918551a4b243b052425054b8b5985198a085b580958042105098b084908443814081a8418031
private theorem box12133_4_gram61_checked : box12133_4_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram61_run (by decide +kernel)

def box12133_4_gram59 : Tree 12 := .split 2 0x51a4a041 1 8 (91174383340237) box12133_4_gram60 box12133_4_gram61
private theorem box12133_4_gram59_checked : box12133_4_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram59_run box12133_4_gram59_left_eq box12133_4_gram59_right_eq box12133_4_gram60_checked box12133_4_gram61_checked

def box12133_4_gram55 : Tree 12 := .split 7 0x54b8b580b0849041b49891844081 1 10 (88303735957384) box12133_4_gram56 box12133_4_gram59
private theorem box12133_4_gram55_checked : box12133_4_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram55_run box12133_4_gram55_left_eq box12133_4_gram55_right_eq box12133_4_gram56_checked box12133_4_gram59_checked

def box12133_4_gram35 : Tree 12 := .split 1 0x8031 4 8 (56947844126972) box12133_4_gram36 box12133_4_gram55
private theorem box12133_4_gram35_checked : box12133_4_gram35.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram35_run box12133_4_gram35_left_eq box12133_4_gram35_right_eq box12133_4_gram36_checked box12133_4_gram55_checked

def box12133_4_gram25 : Tree 12 := .split 0 0x0 1 8 (68282247473649) box12133_4_gram26 box12133_4_gram35
theorem box12133_4_gram25_checked : box12133_4_gram25.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram25_run box12133_4_gram25_left_eq box12133_4_gram25_right_eq box12133_4_gram26_checked box12133_4_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

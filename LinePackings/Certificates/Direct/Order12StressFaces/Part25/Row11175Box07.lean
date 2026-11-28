module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11175_7_start : Option (Grid 12) := box11175_7_startRows.map Grid.ofRows
private theorem box11175_7_start_eq : (some (angleStart row11175Pattern row11175Cuts (206373934487043, 206743370393976))) = box11175_7_start := by decide +kernel

private def box11175_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_start.bind (run row11175Orientation.signs 18 0x72b9b285321082b5b285b3712140b19782b5b28584a9a8b7b1a782b5b285b17387b9b7a9))).map Grid.toRows)
private def box11175_7_gram0_run0 : Option (Grid 12) := box11175_7_gram0_run0Rows.map Grid.ofRows
private theorem box11175_7_gram0_run0_eq : (box11175_7_start.bind (run row11175Orientation.signs 18 0x72b9b285321082b5b285b3712140b19782b5b28584a9a8b7b1a782b5b285b17387b9b7a9)) = box11175_7_gram0_run0 := by decide +kernel

private theorem box11175_7_gram0_run : box11175_7_start.bind (run row11175Orientation.signs 18 0x72b9b285321082b5b285b3712140b19782b5b28584a9a8b7b1a782b5b285b17387b9b7a9) = box11175_7_gram0_run0 :=
  box11175_7_gram0_run0_eq

private def box11175_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram0_run0 0 0 3 6 (107474800770116) false).map Grid.toRows)
private def box11175_7_gram0_left : Option (Grid 12) := box11175_7_gram0_leftRows.map Grid.ofRows
private theorem box11175_7_gram0_left_eq : splitChild? row11175Orientation.signs box11175_7_gram0_run0 0 0 3 6 (107474800770116) false = box11175_7_gram0_left := by decide +kernel

private def box11175_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram0_run0 0 0 3 6 (107474800770116) true).map Grid.toRows)
private def box11175_7_gram0_right : Option (Grid 12) := box11175_7_gram0_rightRows.map Grid.ofRows
private theorem box11175_7_gram0_right_eq : splitChild? row11175Orientation.signs box11175_7_gram0_run0 0 0 3 6 (107474800770116) true = box11175_7_gram0_right := by decide +kernel

private theorem box11175_7_gram1_run : box11175_7_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_7_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_7_gram0_left

private def box11175_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram0_left 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11175_7_gram1_left : Option (Grid 12) := box11175_7_gram1_leftRows.map Grid.ofRows
private theorem box11175_7_gram1_left_eq : splitChild? row11175Orientation.signs box11175_7_gram0_left 0 0 3 4 (102186561241324) false = box11175_7_gram1_left := by decide +kernel

private def box11175_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram0_left 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11175_7_gram1_right : Option (Grid 12) := box11175_7_gram1_rightRows.map Grid.ofRows
private theorem box11175_7_gram1_right_eq : splitChild? row11175Orientation.signs box11175_7_gram0_left 0 0 3 4 (102186561241324) true = box11175_7_gram1_right := by decide +kernel

private theorem box11175_7_gram2_run : box11175_7_gram1_left.bind (run row11175Orientation.signs 0 0x0) = box11175_7_gram1_left :=
  run_from_zero row11175Orientation.signs 0 box11175_7_gram1_left

private def box11175_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram1_left 0 0 3 6 (64310701121448) false).map Grid.toRows)
private def box11175_7_gram2_left : Option (Grid 12) := box11175_7_gram2_leftRows.map Grid.ofRows
private theorem box11175_7_gram2_left_eq : splitChild? row11175Orientation.signs box11175_7_gram1_left 0 0 3 6 (64310701121448) false = box11175_7_gram2_left := by decide +kernel

private def box11175_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram1_left 0 0 3 6 (64310701121448) true).map Grid.toRows)
private def box11175_7_gram2_right : Option (Grid 12) := box11175_7_gram2_rightRows.map Grid.ofRows
private theorem box11175_7_gram2_right_eq : splitChild? row11175Orientation.signs box11175_7_gram1_left 0 0 3 6 (64310701121448) true = box11175_7_gram2_right := by decide +kernel

private def box11175_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram2_left.bind (run row11175Orientation.signs 1 0xb673))).map Grid.toRows)
private def box11175_7_gram3_run0 : Option (Grid 12) := box11175_7_gram3_run0Rows.map Grid.ofRows
private theorem box11175_7_gram3_run0_eq : (box11175_7_gram2_left.bind (run row11175Orientation.signs 1 0xb673)) = box11175_7_gram3_run0 := by decide +kernel

private theorem box11175_7_gram3_run : box11175_7_gram2_left.bind (run row11175Orientation.signs 1 0xb673) = box11175_7_gram3_run0 :=
  box11175_7_gram3_run0_eq

private def box11175_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram3_run0 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11175_7_gram3_left : Option (Grid 12) := box11175_7_gram3_leftRows.map Grid.ofRows
private theorem box11175_7_gram3_left_eq : splitChild? row11175Orientation.signs box11175_7_gram3_run0 0 0 3 4 (61666581357052) false = box11175_7_gram3_left := by decide +kernel

private def box11175_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram3_run0 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11175_7_gram3_right : Option (Grid 12) := box11175_7_gram3_rightRows.map Grid.ofRows
private theorem box11175_7_gram3_right_eq : splitChild? row11175Orientation.signs box11175_7_gram3_run0 0 0 3 4 (61666581357052) true = box11175_7_gram3_right := by decide +kernel

private def box11175_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram3_left.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_7_gram4_run0 : Option (Grid 12) := box11175_7_gram4_run0Rows.map Grid.ofRows
private theorem box11175_7_gram4_run0_eq : (box11175_7_gram3_left.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_7_gram4_run0 := by decide +kernel

private theorem box11175_7_gram4_run : box11175_7_gram3_left.bind (run row11175Orientation.signs 2 0x32404031) = box11175_7_gram4_run0 :=
  box11175_7_gram4_run0_eq

private def box11175_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram4_run0 0 0 3 6 (42728651297114) false).map Grid.toRows)
private def box11175_7_gram4_left : Option (Grid 12) := box11175_7_gram4_leftRows.map Grid.ofRows
private theorem box11175_7_gram4_left_eq : splitChild? row11175Orientation.signs box11175_7_gram4_run0 0 0 3 6 (42728651297114) false = box11175_7_gram4_left := by decide +kernel

private def box11175_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram4_run0 0 0 3 6 (42728651297114) true).map Grid.toRows)
private def box11175_7_gram4_right : Option (Grid 12) := box11175_7_gram4_rightRows.map Grid.ofRows
private theorem box11175_7_gram4_right_eq : splitChild? row11175Orientation.signs box11175_7_gram4_run0 0 0 3 6 (42728651297114) true = box11175_7_gram4_right := by decide +kernel

private def box11175_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram4_left.bind (run row11175Orientation.signs 24 0xb362b671b3713210b176b2858254b6735463b6535462b6526532b37121303210b1737163216332602140406360326031))).map Grid.toRows)
private def box11175_7_gram5_run0 : Option (Grid 12) := box11175_7_gram5_run0Rows.map Grid.ofRows
private theorem box11175_7_gram5_run0_eq : (box11175_7_gram4_left.bind (run row11175Orientation.signs 24 0xb362b671b3713210b176b2858254b6735463b6535462b6526532b37121303210b1737163216332602140406360326031)) = box11175_7_gram5_run0 := by decide +kernel

private theorem box11175_7_gram5_run : box11175_7_gram4_left.bind (run row11175Orientation.signs 24 0xb362b671b3713210b176b2858254b6735463b6535462b6526532b37121303210b1737163216332602140406360326031) = box11175_7_gram5_run0 :=
  box11175_7_gram5_run0_eq

def box11175_7_gram5 : Tree 12 := .close 24 0xb362b671b3713210b176b2858254b6735463b6535462b6526532b37121303210b1737163216332602140406360326031
private theorem box11175_7_gram5_checked : box11175_7_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11175_7_gram5_run (by decide +kernel)

private def box11175_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram4_right.bind (run row11175Orientation.signs 5 0x9364b673b07370636031))).map Grid.toRows)
private def box11175_7_gram6_run0 : Option (Grid 12) := box11175_7_gram6_run0Rows.map Grid.ofRows
private theorem box11175_7_gram6_run0_eq : (box11175_7_gram4_right.bind (run row11175Orientation.signs 5 0x9364b673b07370636031)) = box11175_7_gram6_run0 := by decide +kernel

private theorem box11175_7_gram6_run : box11175_7_gram4_right.bind (run row11175Orientation.signs 5 0x9364b673b07370636031) = box11175_7_gram6_run0 :=
  box11175_7_gram6_run0_eq

private def box11175_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram6_run0 0 0 3 4 (41406591414916) false).map Grid.toRows)
private def box11175_7_gram6_left : Option (Grid 12) := box11175_7_gram6_leftRows.map Grid.ofRows
private theorem box11175_7_gram6_left_eq : splitChild? row11175Orientation.signs box11175_7_gram6_run0 0 0 3 4 (41406591414916) false = box11175_7_gram6_left := by decide +kernel

private def box11175_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram6_run0 0 0 3 4 (41406591414916) true).map Grid.toRows)
private def box11175_7_gram6_right : Option (Grid 12) := box11175_7_gram6_rightRows.map Grid.ofRows
private theorem box11175_7_gram6_right_eq : splitChild? row11175Orientation.signs box11175_7_gram6_run0 0 0 3 4 (41406591414916) true = box11175_7_gram6_right := by decide +kernel

private def box11175_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram6_left.bind (run row11175Orientation.signs 24 0xb972b962b671b271b62072b9b09892b7b097b285b1737263824390313260b39893649164849391436143604393414031))).map Grid.toRows)
private def box11175_7_gram7_run0 : Option (Grid 12) := box11175_7_gram7_run0Rows.map Grid.ofRows
private theorem box11175_7_gram7_run0_eq : (box11175_7_gram6_left.bind (run row11175Orientation.signs 24 0xb972b962b671b271b62072b9b09892b7b097b285b1737263824390313260b39893649164849391436143604393414031)) = box11175_7_gram7_run0 := by decide +kernel

private theorem box11175_7_gram7_run : box11175_7_gram6_left.bind (run row11175Orientation.signs 24 0xb972b962b671b271b62072b9b09892b7b097b285b1737263824390313260b39893649164849391436143604393414031) = box11175_7_gram7_run0 :=
  box11175_7_gram7_run0_eq

def box11175_7_gram7 : Tree 12 := .close 24 0xb972b962b671b271b62072b9b09892b7b097b285b1737263824390313260b39893649164849391436143604393414031
private theorem box11175_7_gram7_checked : box11175_7_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11175_7_gram7_run (by decide +kernel)

private def box11175_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram6_right.bind (run row11175Orientation.signs 9 0xb285b263b6538243b6526532324084934031))).map Grid.toRows)
private def box11175_7_gram8_run0 : Option (Grid 12) := box11175_7_gram8_run0Rows.map Grid.ofRows
private theorem box11175_7_gram8_run0_eq : (box11175_7_gram6_right.bind (run row11175Orientation.signs 9 0xb285b263b6538243b6526532324084934031)) = box11175_7_gram8_run0 := by decide +kernel

private theorem box11175_7_gram8_run : box11175_7_gram6_right.bind (run row11175Orientation.signs 9 0xb285b263b6538243b6526532324084934031) = box11175_7_gram8_run0 :=
  box11175_7_gram8_run0_eq

def box11175_7_gram8 : Tree 12 := .close 9 0xb285b263b6538243b6526532324084934031
private theorem box11175_7_gram8_checked : box11175_7_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram8_run (by decide +kernel)

def box11175_7_gram6 : Tree 12 := .split 5 0x9364b673b07370636031 3 4 (41406591414916) box11175_7_gram7 box11175_7_gram8
private theorem box11175_7_gram6_checked : box11175_7_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_7_gram6_run box11175_7_gram6_left_eq box11175_7_gram6_right_eq box11175_7_gram7_checked box11175_7_gram8_checked

def box11175_7_gram4 : Tree 12 := .split 2 0x32404031 3 6 (42728651297114) box11175_7_gram5 box11175_7_gram6
private theorem box11175_7_gram4_checked : box11175_7_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_7_gram4_run box11175_7_gram4_left_eq box11175_7_gram4_right_eq box11175_7_gram5_checked box11175_7_gram6_checked

private def box11175_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram3_right.bind (run row11175Orientation.signs 15 0xb632b671b371b7212130b176b28582657263b6532143b652653232404031))).map Grid.toRows)
private def box11175_7_gram9_run0 : Option (Grid 12) := box11175_7_gram9_run0Rows.map Grid.ofRows
private theorem box11175_7_gram9_run0_eq : (box11175_7_gram3_right.bind (run row11175Orientation.signs 15 0xb632b671b371b7212130b176b28582657263b6532143b652653232404031)) = box11175_7_gram9_run0 := by decide +kernel

private theorem box11175_7_gram9_run : box11175_7_gram3_right.bind (run row11175Orientation.signs 15 0xb632b671b371b7212130b176b28582657263b6532143b652653232404031) = box11175_7_gram9_run0 :=
  box11175_7_gram9_run0_eq

def box11175_7_gram9 : Tree 12 := .close 15 0xb632b671b371b7212130b176b28582657263b6532143b652653232404031
private theorem box11175_7_gram9_checked : box11175_7_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram9_run (by decide +kernel)

def box11175_7_gram3 : Tree 12 := .split 1 0xb673 3 4 (61666581357052) box11175_7_gram4 box11175_7_gram9
private theorem box11175_7_gram3_checked : box11175_7_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_7_gram3_run box11175_7_gram3_left_eq box11175_7_gram3_right_eq box11175_7_gram4_checked box11175_7_gram9_checked

private theorem box11175_7_gram10_run : box11175_7_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_7_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_7_gram2_right

private def box11175_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11175_7_gram10_left : Option (Grid 12) := box11175_7_gram10_leftRows.map Grid.ofRows
private theorem box11175_7_gram10_left_eq : splitChild? row11175Orientation.signs box11175_7_gram2_right 0 0 3 4 (61666581357052) false = box11175_7_gram10_left := by decide +kernel

private def box11175_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11175_7_gram10_right : Option (Grid 12) := box11175_7_gram10_rightRows.map Grid.ofRows
private theorem box11175_7_gram10_right_eq : splitChild? row11175Orientation.signs box11175_7_gram2_right 0 0 3 4 (61666581357052) true = box11175_7_gram10_right := by decide +kernel

private def box11175_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram10_left.bind (run row11175Orientation.signs 7 0xb371b17332402140b39893644031))).map Grid.toRows)
private def box11175_7_gram11_run0 : Option (Grid 12) := box11175_7_gram11_run0Rows.map Grid.ofRows
private theorem box11175_7_gram11_run0_eq : (box11175_7_gram10_left.bind (run row11175Orientation.signs 7 0xb371b17332402140b39893644031)) = box11175_7_gram11_run0 := by decide +kernel

private theorem box11175_7_gram11_run : box11175_7_gram10_left.bind (run row11175Orientation.signs 7 0xb371b17332402140b39893644031) = box11175_7_gram11_run0 :=
  box11175_7_gram11_run0_eq

private def box11175_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram11_run0 0 0 3 6 (85892750945782) false).map Grid.toRows)
private def box11175_7_gram11_left : Option (Grid 12) := box11175_7_gram11_leftRows.map Grid.ofRows
private theorem box11175_7_gram11_left_eq : splitChild? row11175Orientation.signs box11175_7_gram11_run0 0 0 3 6 (85892750945782) false = box11175_7_gram11_left := by decide +kernel

private def box11175_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_7_gram11_run0 0 0 3 6 (85892750945782) true).map Grid.toRows)
private def box11175_7_gram11_right : Option (Grid 12) := box11175_7_gram11_rightRows.map Grid.ofRows
private theorem box11175_7_gram11_right_eq : splitChild? row11175Orientation.signs box11175_7_gram11_run0 0 0 3 6 (85892750945782) true = box11175_7_gram11_right := by decide +kernel

private def box11175_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram11_left.bind (run row11175Orientation.signs 18 0x31b2b172b352b27172613261213072b992b73276b28572b992b782b5b28582b5b2717263))).map Grid.toRows)
private def box11175_7_gram12_run0 : Option (Grid 12) := box11175_7_gram12_run0Rows.map Grid.ofRows
private theorem box11175_7_gram12_run0_eq : (box11175_7_gram11_left.bind (run row11175Orientation.signs 18 0x31b2b172b352b27172613261213072b992b73276b28572b992b782b5b28582b5b2717263)) = box11175_7_gram12_run0 := by decide +kernel

private theorem box11175_7_gram12_run : box11175_7_gram11_left.bind (run row11175Orientation.signs 18 0x31b2b172b352b27172613261213072b992b73276b28572b992b782b5b28582b5b2717263) = box11175_7_gram12_run0 :=
  box11175_7_gram12_run0_eq

def box11175_7_gram12 : Tree 12 := .close 18 0x31b2b172b352b27172613261213072b992b73276b28572b992b782b5b28582b5b2717263
private theorem box11175_7_gram12_checked : box11175_7_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box11175_7_gram12_run (by decide +kernel)

private def box11175_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram11_right.bind (run row11175Orientation.signs 22 0xb852b2717261213082b992b892b7b296327682b5b673b173b643b36172b9b39892b7b29792769364b6737263))).map Grid.toRows)
private def box11175_7_gram13_run0 : Option (Grid 12) := box11175_7_gram13_run0Rows.map Grid.ofRows
private theorem box11175_7_gram13_run0_eq : (box11175_7_gram11_right.bind (run row11175Orientation.signs 22 0xb852b2717261213082b992b892b7b296327682b5b673b173b643b36172b9b39892b7b29792769364b6737263)) = box11175_7_gram13_run0 := by decide +kernel

private theorem box11175_7_gram13_run : box11175_7_gram11_right.bind (run row11175Orientation.signs 22 0xb852b2717261213082b992b892b7b296327682b5b673b173b643b36172b9b39892b7b29792769364b6737263) = box11175_7_gram13_run0 :=
  box11175_7_gram13_run0_eq

def box11175_7_gram13 : Tree 12 := .close 22 0xb852b2717261213082b992b892b7b296327682b5b673b173b643b36172b9b39892b7b29792769364b6737263
private theorem box11175_7_gram13_checked : box11175_7_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram13_run (by decide +kernel)

def box11175_7_gram11 : Tree 12 := .split 7 0xb371b17332402140b39893644031 3 6 (85892750945782) box11175_7_gram12 box11175_7_gram13
private theorem box11175_7_gram11_checked : box11175_7_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box11175_7_gram11_run box11175_7_gram11_left_eq box11175_7_gram11_right_eq box11175_7_gram12_checked box11175_7_gram13_checked

private def box11175_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram10_right.bind (run row11175Orientation.signs 17 0xb28772b682b5b685b285b673b2737263865365435432824032405420b39893644031))).map Grid.toRows)
private def box11175_7_gram14_run0 : Option (Grid 12) := box11175_7_gram14_run0Rows.map Grid.ofRows
private theorem box11175_7_gram14_run0_eq : (box11175_7_gram10_right.bind (run row11175Orientation.signs 17 0xb28772b682b5b685b285b673b2737263865365435432824032405420b39893644031)) = box11175_7_gram14_run0 := by decide +kernel

private theorem box11175_7_gram14_run : box11175_7_gram10_right.bind (run row11175Orientation.signs 17 0xb28772b682b5b685b285b673b2737263865365435432824032405420b39893644031) = box11175_7_gram14_run0 :=
  box11175_7_gram14_run0_eq

def box11175_7_gram14 : Tree 12 := .close 17 0xb28772b682b5b685b285b673b2737263865365435432824032405420b39893644031
private theorem box11175_7_gram14_checked : box11175_7_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram14_run (by decide +kernel)

def box11175_7_gram10 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11175_7_gram11 box11175_7_gram14
private theorem box11175_7_gram10_checked : box11175_7_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_7_gram10_run box11175_7_gram10_left_eq box11175_7_gram10_right_eq box11175_7_gram11_checked box11175_7_gram14_checked

def box11175_7_gram2 : Tree 12 := .split 0 0x0 3 6 (64310701121448) box11175_7_gram3 box11175_7_gram10
private theorem box11175_7_gram2_checked : box11175_7_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_7_gram2_run box11175_7_gram2_left_eq box11175_7_gram2_right_eq box11175_7_gram3_checked box11175_7_gram10_checked

private def box11175_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_7_gram15_run0 : Option (Grid 12) := box11175_7_gram15_run0Rows.map Grid.ofRows
private theorem box11175_7_gram15_run0_eq : (box11175_7_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_7_gram15_run0 := by decide +kernel

private theorem box11175_7_gram15_run : box11175_7_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_7_gram15_run0 :=
  box11175_7_gram15_run0_eq

def box11175_7_gram15 : Tree 12 := .close 1 0x3041
private theorem box11175_7_gram15_checked : box11175_7_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram15_run (by decide +kernel)

def box11175_7_gram1 : Tree 12 := .split 0 0x0 3 4 (102186561241324) box11175_7_gram2 box11175_7_gram15
private theorem box11175_7_gram1_checked : box11175_7_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_7_gram1_run box11175_7_gram1_left_eq box11175_7_gram1_right_eq box11175_7_gram2_checked box11175_7_gram15_checked

private def box11175_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_7_gram0_right.bind (run row11175Orientation.signs 14 0x72b992b8b29892b7b297928682b5b271726121303276639443628631))).map Grid.toRows)
private def box11175_7_gram16_run0 : Option (Grid 12) := box11175_7_gram16_run0Rows.map Grid.ofRows
private theorem box11175_7_gram16_run0_eq : (box11175_7_gram0_right.bind (run row11175Orientation.signs 14 0x72b992b8b29892b7b297928682b5b271726121303276639443628631)) = box11175_7_gram16_run0 := by decide +kernel

private theorem box11175_7_gram16_run : box11175_7_gram0_right.bind (run row11175Orientation.signs 14 0x72b992b8b29892b7b297928682b5b271726121303276639443628631) = box11175_7_gram16_run0 :=
  box11175_7_gram16_run0_eq

def box11175_7_gram16 : Tree 12 := .close 14 0x72b992b8b29892b7b297928682b5b271726121303276639443628631
private theorem box11175_7_gram16_checked : box11175_7_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_7_gram16_run (by decide +kernel)

def box11175_7_gram0 : Tree 12 := .split 18 0x72b9b285321082b5b285b3712140b19782b5b28584a9a8b7b1a782b5b285b17387b9b7a9 3 6 (107474800770116) box11175_7_gram1 box11175_7_gram16
private theorem box11175_7_gram0_checked : box11175_7_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_7_start = true :=
  Tree.checkToFrom_split_eq box11175_7_gram0_run box11175_7_gram0_left_eq box11175_7_gram0_right_eq box11175_7_gram1_checked box11175_7_gram16_checked

def box11175_7 : CoherenceTree 12 := .box box11175_7_gram0

theorem box11175_7_checked : box11175_7.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11175_7_gram0)
    box11175_7_start_eq box11175_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11175_8_start : Option (Grid 12) := box11175_8_startRows.map Grid.ofRows
private theorem box11175_8_start_eq : (some (angleStart row11175Pattern row11175Cuts (206743370393976, 207112806300908))) = box11175_8_start := by decide +kernel

private def box11175_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_start.bind (run row11175Orientation.signs 16 0x72b9b28582b5b285b3713210b19782b5b285a3b7b1a782b5b285b1732140b7a9))).map Grid.toRows)
private def box11175_8_gram0_run0 : Option (Grid 12) := box11175_8_gram0_run0Rows.map Grid.ofRows
private theorem box11175_8_gram0_run0_eq : (box11175_8_start.bind (run row11175Orientation.signs 16 0x72b9b28582b5b285b3713210b19782b5b285a3b7b1a782b5b285b1732140b7a9)) = box11175_8_gram0_run0 := by decide +kernel

private theorem box11175_8_gram0_run : box11175_8_start.bind (run row11175Orientation.signs 16 0x72b9b28582b5b285b3713210b19782b5b285a3b7b1a782b5b285b1732140b7a9) = box11175_8_gram0_run0 :=
  box11175_8_gram0_run0_eq

private def box11175_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram0_run0 0 0 3 6 (110624088179950) false).map Grid.toRows)
private def box11175_8_gram0_left : Option (Grid 12) := box11175_8_gram0_leftRows.map Grid.ofRows
private theorem box11175_8_gram0_left_eq : splitChild? row11175Orientation.signs box11175_8_gram0_run0 0 0 3 6 (110624088179950) false = box11175_8_gram0_left := by decide +kernel

private def box11175_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram0_run0 0 0 3 6 (110624088179950) true).map Grid.toRows)
private def box11175_8_gram0_right : Option (Grid 12) := box11175_8_gram0_rightRows.map Grid.ofRows
private theorem box11175_8_gram0_right_eq : splitChild? row11175Orientation.signs box11175_8_gram0_run0 0 0 3 6 (110624088179950) true = box11175_8_gram0_right := by decide +kernel

private theorem box11175_8_gram1_run : box11175_8_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_8_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_8_gram0_left

private def box11175_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram0_left 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11175_8_gram1_left : Option (Grid 12) := box11175_8_gram1_leftRows.map Grid.ofRows
private theorem box11175_8_gram1_left_eq : splitChild? row11175Orientation.signs box11175_8_gram0_left 0 0 3 4 (102681399283098) false = box11175_8_gram1_left := by decide +kernel

private def box11175_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram0_left 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11175_8_gram1_right : Option (Grid 12) := box11175_8_gram1_rightRows.map Grid.ofRows
private theorem box11175_8_gram1_right_eq : splitChild? row11175Orientation.signs box11175_8_gram0_left 0 0 3 4 (102681399283098) true = box11175_8_gram1_right := by decide +kernel

private theorem box11175_8_gram2_run : box11175_8_gram1_left.bind (run row11175Orientation.signs 0 0x0) = box11175_8_gram1_left :=
  run_from_zero row11175Orientation.signs 0 box11175_8_gram1_left

private def box11175_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram1_left 0 0 3 6 (66427561289021) false).map Grid.toRows)
private def box11175_8_gram2_left : Option (Grid 12) := box11175_8_gram2_leftRows.map Grid.ofRows
private theorem box11175_8_gram2_left_eq : splitChild? row11175Orientation.signs box11175_8_gram1_left 0 0 3 6 (66427561289021) false = box11175_8_gram2_left := by decide +kernel

private def box11175_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram1_left 0 0 3 6 (66427561289021) true).map Grid.toRows)
private def box11175_8_gram2_right : Option (Grid 12) := box11175_8_gram2_rightRows.map Grid.ofRows
private theorem box11175_8_gram2_right_eq : splitChild? row11175Orientation.signs box11175_8_gram1_left 0 0 3 6 (66427561289021) true = box11175_8_gram2_right := by decide +kernel

private def box11175_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram2_left.bind (run row11175Orientation.signs 2 0xb6737063))).map Grid.toRows)
private def box11175_8_gram3_run0 : Option (Grid 12) := box11175_8_gram3_run0Rows.map Grid.ofRows
private theorem box11175_8_gram3_run0_eq : (box11175_8_gram2_left.bind (run row11175Orientation.signs 2 0xb6737063)) = box11175_8_gram3_run0 := by decide +kernel

private theorem box11175_8_gram3_run : box11175_8_gram2_left.bind (run row11175Orientation.signs 2 0xb6737063) = box11175_8_gram3_run0 :=
  box11175_8_gram3_run0_eq

private def box11175_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram3_run0 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11175_8_gram3_left : Option (Grid 12) := box11175_8_gram3_leftRows.map Grid.ofRows
private theorem box11175_8_gram3_left_eq : splitChild? row11175Orientation.signs box11175_8_gram3_run0 0 0 3 4 (62456216840595) false = box11175_8_gram3_left := by decide +kernel

private def box11175_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram3_run0 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11175_8_gram3_right : Option (Grid 12) := box11175_8_gram3_rightRows.map Grid.ofRows
private theorem box11175_8_gram3_right_eq : splitChild? row11175Orientation.signs box11175_8_gram3_run0 0 0 3 4 (62456216840595) true = box11175_8_gram3_right := by decide +kernel

private def box11175_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram3_left.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_8_gram4_run0 : Option (Grid 12) := box11175_8_gram4_run0Rows.map Grid.ofRows
private theorem box11175_8_gram4_run0_eq : (box11175_8_gram3_left.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_8_gram4_run0 := by decide +kernel

private theorem box11175_8_gram4_run : box11175_8_gram3_left.bind (run row11175Orientation.signs 2 0x32404031) = box11175_8_gram4_run0 :=
  box11175_8_gram4_run0_eq

private def box11175_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram4_run0 0 0 3 6 (44329297843556) false).map Grid.toRows)
private def box11175_8_gram4_left : Option (Grid 12) := box11175_8_gram4_leftRows.map Grid.ofRows
private theorem box11175_8_gram4_left_eq : splitChild? row11175Orientation.signs box11175_8_gram4_run0 0 0 3 6 (44329297843556) false = box11175_8_gram4_left := by decide +kernel

private def box11175_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram4_run0 0 0 3 6 (44329297843556) true).map Grid.toRows)
private def box11175_8_gram4_right : Option (Grid 12) := box11175_8_gram4_rightRows.map Grid.ofRows
private theorem box11175_8_gram4_right_eq : splitChild? row11175Orientation.signs box11175_8_gram4_run0 0 0 3 6 (44329297843556) true = box11175_8_gram4_right := by decide +kernel

private def box11175_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram4_left.bind (run row11175Orientation.signs 32 0x63b565b3b673b3426532b3713210b1762176b285825454634263b653b63265322130321072b992b782b5b685b285825454632163865354626532213032107263216321303210b6732163b37132602140b173716360326031))).map Grid.toRows)
private def box11175_8_gram5_run0 : Option (Grid 12) := box11175_8_gram5_run0Rows.map Grid.ofRows
private theorem box11175_8_gram5_run0_eq : (box11175_8_gram4_left.bind (run row11175Orientation.signs 32 0x63b565b3b673b3426532b3713210b1762176b285825454634263b653b63265322130321072b992b782b5b685b285825454632163865354626532213032107263216321303210b6732163b37132602140b173716360326031)) = box11175_8_gram5_run0 := by decide +kernel

private def box11175_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram5_run0.bind (run row11175Orientation.signs 12 0x63b565b3b673b3426532b3713210b1762176b28582545463))).map Grid.toRows)
private def box11175_8_gram5_run32 : Option (Grid 12) := box11175_8_gram5_run32Rows.map Grid.ofRows
private theorem box11175_8_gram5_run32_eq : (box11175_8_gram5_run0.bind (run row11175Orientation.signs 12 0x63b565b3b673b3426532b3713210b1762176b28582545463)) = box11175_8_gram5_run32 := by decide +kernel

private theorem box11175_8_gram5_run : box11175_8_gram4_left.bind (run row11175Orientation.signs 44 0x63b565b3b673b3426532b3713210b1762176b285825454634263b653b63265322130321072b992b782b5b685b285825454632163865354626532213032107263216321303210b6732163b37132602140b173716360326031) = box11175_8_gram5_run32 :=
  run_from_eq row11175Orientation.signs 32 12 0x63b565b3b673b3426532b3713210b1762176b285825454634263b653b63265322130321072b992b782b5b685b285825454632163865354626532213032107263216321303210b6732163b37132602140b173716360326031 box11175_8_gram5_run0_eq (box11175_8_gram5_run32_eq)

def box11175_8_gram5 : Tree 12 := .close 44 0x63b565b3b673b3426532b3713210b1762176b285825454634263b653b63265322130321072b992b782b5b685b285825454632163865354626532213032107263216321303210b6732163b37132602140b173716360326031
private theorem box11175_8_gram5_checked : box11175_8_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11175_8_gram5_run (by decide +kernel)

private def box11175_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram4_right.bind (run row11175Orientation.signs 6 0xb6719364b673b07370636031))).map Grid.toRows)
private def box11175_8_gram6_run0 : Option (Grid 12) := box11175_8_gram6_run0Rows.map Grid.ofRows
private theorem box11175_8_gram6_run0_eq : (box11175_8_gram4_right.bind (run row11175Orientation.signs 6 0xb6719364b673b07370636031)) = box11175_8_gram6_run0 := by decide +kernel

private theorem box11175_8_gram6_run : box11175_8_gram4_right.bind (run row11175Orientation.signs 6 0xb6719364b673b07370636031) = box11175_8_gram6_run0 :=
  box11175_8_gram6_run0_eq

private def box11175_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram6_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11175_8_gram6_left : Option (Grid 12) := box11175_8_gram6_leftRows.map Grid.ofRows
private theorem box11175_8_gram6_left_eq : splitChild? row11175Orientation.signs box11175_8_gram6_run0 0 0 3 4 (42343625619343) false = box11175_8_gram6_left := by decide +kernel

private def box11175_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram6_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11175_8_gram6_right : Option (Grid 12) := box11175_8_gram6_rightRows.map Grid.ofRows
private theorem box11175_8_gram6_right_eq : splitChild? row11175Orientation.signs box11175_8_gram6_run0 0 0 3 4 (42343625619343) true = box11175_8_gram6_right := by decide +kernel

private def box11175_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram6_left.bind (run row11175Orientation.signs 32 0xb296928682b5b285b67386438243b362b671b371b271b62072b9b09892b7b09782b5b28586948493b173726342638243903132602140b39893649164849391436143604393414031))).map Grid.toRows)
private def box11175_8_gram7_run0 : Option (Grid 12) := box11175_8_gram7_run0Rows.map Grid.ofRows
private theorem box11175_8_gram7_run0_eq : (box11175_8_gram6_left.bind (run row11175Orientation.signs 32 0xb296928682b5b285b67386438243b362b671b371b271b62072b9b09892b7b09782b5b28586948493b173726342638243903132602140b39893649164849391436143604393414031)) = box11175_8_gram7_run0 := by decide +kernel

private def box11175_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram7_run0.bind (run row11175Orientation.signs 4 0xb296928682b5b285))).map Grid.toRows)
private def box11175_8_gram7_run32 : Option (Grid 12) := box11175_8_gram7_run32Rows.map Grid.ofRows
private theorem box11175_8_gram7_run32_eq : (box11175_8_gram7_run0.bind (run row11175Orientation.signs 4 0xb296928682b5b285)) = box11175_8_gram7_run32 := by decide +kernel

private theorem box11175_8_gram7_run : box11175_8_gram6_left.bind (run row11175Orientation.signs 36 0xb296928682b5b285b67386438243b362b671b371b271b62072b9b09892b7b09782b5b28586948493b173726342638243903132602140b39893649164849391436143604393414031) = box11175_8_gram7_run32 :=
  run_from_eq row11175Orientation.signs 32 4 0xb296928682b5b285b67386438243b362b671b371b271b62072b9b09892b7b09782b5b28586948493b173726342638243903132602140b39893649164849391436143604393414031 box11175_8_gram7_run0_eq (box11175_8_gram7_run32_eq)

def box11175_8_gram7 : Tree 12 := .close 36 0xb296928682b5b285b67386438243b362b671b371b271b62072b9b09892b7b09782b5b28586948493b173726342638243903132602140b39893649164849391436143604393414031
private theorem box11175_8_gram7_checked : box11175_8_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11175_8_gram7_run (by decide +kernel)

private def box11175_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram6_right.bind (run row11175Orientation.signs 12 0xb285b263b6538243b6526532849032408493904390414031))).map Grid.toRows)
private def box11175_8_gram8_run0 : Option (Grid 12) := box11175_8_gram8_run0Rows.map Grid.ofRows
private theorem box11175_8_gram8_run0_eq : (box11175_8_gram6_right.bind (run row11175Orientation.signs 12 0xb285b263b6538243b6526532849032408493904390414031)) = box11175_8_gram8_run0 := by decide +kernel

private theorem box11175_8_gram8_run : box11175_8_gram6_right.bind (run row11175Orientation.signs 12 0xb285b263b6538243b6526532849032408493904390414031) = box11175_8_gram8_run0 :=
  box11175_8_gram8_run0_eq

def box11175_8_gram8 : Tree 12 := .close 12 0xb285b263b6538243b6526532849032408493904390414031
private theorem box11175_8_gram8_checked : box11175_8_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram8_run (by decide +kernel)

def box11175_8_gram6 : Tree 12 := .split 6 0xb6719364b673b07370636031 3 4 (42343625619343) box11175_8_gram7 box11175_8_gram8
private theorem box11175_8_gram6_checked : box11175_8_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_8_gram6_run box11175_8_gram6_left_eq box11175_8_gram6_right_eq box11175_8_gram7_checked box11175_8_gram8_checked

def box11175_8_gram4 : Tree 12 := .split 2 0x32404031 3 6 (44329297843556) box11175_8_gram5 box11175_8_gram6
private theorem box11175_8_gram4_checked : box11175_8_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_8_gram4_run box11175_8_gram4_left_eq box11175_8_gram4_right_eq box11175_8_gram5_checked box11175_8_gram6_checked

private def box11175_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram3_right.bind (run row11175Orientation.signs 21 0xb764b67374b2b732b632b4327432b371742072b992b7b386b176b685b285826572638652653232404031))).map Grid.toRows)
private def box11175_8_gram9_run0 : Option (Grid 12) := box11175_8_gram9_run0Rows.map Grid.ofRows
private theorem box11175_8_gram9_run0_eq : (box11175_8_gram3_right.bind (run row11175Orientation.signs 21 0xb764b67374b2b732b632b4327432b371742072b992b7b386b176b685b285826572638652653232404031)) = box11175_8_gram9_run0 := by decide +kernel

private theorem box11175_8_gram9_run : box11175_8_gram3_right.bind (run row11175Orientation.signs 21 0xb764b67374b2b732b632b4327432b371742072b992b7b386b176b685b285826572638652653232404031) = box11175_8_gram9_run0 :=
  box11175_8_gram9_run0_eq

def box11175_8_gram9 : Tree 12 := .close 21 0xb764b67374b2b732b632b4327432b371742072b992b7b386b176b685b285826572638652653232404031
private theorem box11175_8_gram9_checked : box11175_8_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram9_run (by decide +kernel)

def box11175_8_gram3 : Tree 12 := .split 2 0xb6737063 3 4 (62456216840595) box11175_8_gram4 box11175_8_gram9
private theorem box11175_8_gram3_checked : box11175_8_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_8_gram3_run box11175_8_gram3_left_eq box11175_8_gram3_right_eq box11175_8_gram4_checked box11175_8_gram9_checked

private theorem box11175_8_gram10_run : box11175_8_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_8_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_8_gram2_right

private def box11175_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11175_8_gram10_left : Option (Grid 12) := box11175_8_gram10_leftRows.map Grid.ofRows
private theorem box11175_8_gram10_left_eq : splitChild? row11175Orientation.signs box11175_8_gram2_right 0 0 3 4 (62456216840595) false = box11175_8_gram10_left := by decide +kernel

private def box11175_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11175_8_gram10_right : Option (Grid 12) := box11175_8_gram10_rightRows.map Grid.ofRows
private theorem box11175_8_gram10_right_eq : splitChild? row11175Orientation.signs box11175_8_gram2_right 0 0 3 4 (62456216840595) true = box11175_8_gram10_right := by decide +kernel

private def box11175_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram10_left.bind (run row11175Orientation.signs 6 0xb17332402140b39893644031))).map Grid.toRows)
private def box11175_8_gram11_run0 : Option (Grid 12) := box11175_8_gram11_run0Rows.map Grid.ofRows
private theorem box11175_8_gram11_run0_eq : (box11175_8_gram10_left.bind (run row11175Orientation.signs 6 0xb17332402140b39893644031)) = box11175_8_gram11_run0 := by decide +kernel

private theorem box11175_8_gram11_run : box11175_8_gram10_left.bind (run row11175Orientation.signs 6 0xb17332402140b39893644031) = box11175_8_gram11_run0 :=
  box11175_8_gram11_run0_eq

private def box11175_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram11_run0 0 0 3 6 (88525824734485) false).map Grid.toRows)
private def box11175_8_gram11_left : Option (Grid 12) := box11175_8_gram11_leftRows.map Grid.ofRows
private theorem box11175_8_gram11_left_eq : splitChild? row11175Orientation.signs box11175_8_gram11_run0 0 0 3 6 (88525824734485) false = box11175_8_gram11_left := by decide +kernel

private def box11175_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_8_gram11_run0 0 0 3 6 (88525824734485) true).map Grid.toRows)
private def box11175_8_gram11_right : Option (Grid 12) := box11175_8_gram11_rightRows.map Grid.ofRows
private theorem box11175_8_gram11_right_eq : splitChild? row11175Orientation.signs box11175_8_gram11_run0 0 0 3 6 (88525824734485) true = box11175_8_gram11_right := by decide +kernel

private def box11175_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram11_left.bind (run row11175Orientation.signs 20 0x72b992b8b29892b782b5b285b2717261213072b992b7327682b5b27172b992b7b28582b5b2717263))).map Grid.toRows)
private def box11175_8_gram12_run0 : Option (Grid 12) := box11175_8_gram12_run0Rows.map Grid.ofRows
private theorem box11175_8_gram12_run0_eq : (box11175_8_gram11_left.bind (run row11175Orientation.signs 20 0x72b992b8b29892b782b5b285b2717261213072b992b7327682b5b27172b992b7b28582b5b2717263)) = box11175_8_gram12_run0 := by decide +kernel

private theorem box11175_8_gram12_run : box11175_8_gram11_left.bind (run row11175Orientation.signs 20 0x72b992b8b29892b782b5b285b2717261213072b992b7327682b5b27172b992b7b28582b5b2717263) = box11175_8_gram12_run0 :=
  box11175_8_gram12_run0_eq

def box11175_8_gram12 : Tree 12 := .close 20 0x72b992b8b29892b782b5b285b2717261213072b992b7327682b5b27172b992b7b28582b5b2717263
private theorem box11175_8_gram12_checked : box11175_8_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box11175_8_gram12_run (by decide +kernel)

private def box11175_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram11_right.bind (run row11175Orientation.signs 15 0xb296b285b673b643b36192b782b5b673b172b271b361b3989364b6737263))).map Grid.toRows)
private def box11175_8_gram13_run0 : Option (Grid 12) := box11175_8_gram13_run0Rows.map Grid.ofRows
private theorem box11175_8_gram13_run0_eq : (box11175_8_gram11_right.bind (run row11175Orientation.signs 15 0xb296b285b673b643b36192b782b5b673b172b271b361b3989364b6737263)) = box11175_8_gram13_run0 := by decide +kernel

private theorem box11175_8_gram13_run : box11175_8_gram11_right.bind (run row11175Orientation.signs 15 0xb296b285b673b643b36192b782b5b673b172b271b361b3989364b6737263) = box11175_8_gram13_run0 :=
  box11175_8_gram13_run0_eq

def box11175_8_gram13 : Tree 12 := .close 15 0xb296b285b673b643b36192b782b5b673b172b271b361b3989364b6737263
private theorem box11175_8_gram13_checked : box11175_8_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram13_run (by decide +kernel)

def box11175_8_gram11 : Tree 12 := .split 6 0xb17332402140b39893644031 3 6 (88525824734485) box11175_8_gram12 box11175_8_gram13
private theorem box11175_8_gram11_checked : box11175_8_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box11175_8_gram11_run box11175_8_gram11_left_eq box11175_8_gram11_right_eq box11175_8_gram12_checked box11175_8_gram13_checked

private def box11175_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram10_right.bind (run row11175Orientation.signs 6 0xb297b2857263824032404031))).map Grid.toRows)
private def box11175_8_gram14_run0 : Option (Grid 12) := box11175_8_gram14_run0Rows.map Grid.ofRows
private theorem box11175_8_gram14_run0_eq : (box11175_8_gram10_right.bind (run row11175Orientation.signs 6 0xb297b2857263824032404031)) = box11175_8_gram14_run0 := by decide +kernel

private theorem box11175_8_gram14_run : box11175_8_gram10_right.bind (run row11175Orientation.signs 6 0xb297b2857263824032404031) = box11175_8_gram14_run0 :=
  box11175_8_gram14_run0_eq

def box11175_8_gram14 : Tree 12 := .close 6 0xb297b2857263824032404031
private theorem box11175_8_gram14_checked : box11175_8_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram14_run (by decide +kernel)

def box11175_8_gram10 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11175_8_gram11 box11175_8_gram14
private theorem box11175_8_gram10_checked : box11175_8_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_8_gram10_run box11175_8_gram10_left_eq box11175_8_gram10_right_eq box11175_8_gram11_checked box11175_8_gram14_checked

def box11175_8_gram2 : Tree 12 := .split 0 0x0 3 6 (66427561289021) box11175_8_gram3 box11175_8_gram10
private theorem box11175_8_gram2_checked : box11175_8_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_8_gram2_run box11175_8_gram2_left_eq box11175_8_gram2_right_eq box11175_8_gram3_checked box11175_8_gram10_checked

private def box11175_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_8_gram15_run0 : Option (Grid 12) := box11175_8_gram15_run0Rows.map Grid.ofRows
private theorem box11175_8_gram15_run0_eq : (box11175_8_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_8_gram15_run0 := by decide +kernel

private theorem box11175_8_gram15_run : box11175_8_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_8_gram15_run0 :=
  box11175_8_gram15_run0_eq

def box11175_8_gram15 : Tree 12 := .close 1 0x3041
private theorem box11175_8_gram15_checked : box11175_8_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram15_run (by decide +kernel)

def box11175_8_gram1 : Tree 12 := .split 0 0x0 3 4 (102681399283098) box11175_8_gram2 box11175_8_gram15
private theorem box11175_8_gram1_checked : box11175_8_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_8_gram1_run box11175_8_gram1_left_eq box11175_8_gram1_right_eq box11175_8_gram2_checked box11175_8_gram15_checked

private def box11175_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_8_gram0_right.bind (run row11175Orientation.signs 19 0xb296b285b673b361b63192b782b5b673b172b27172612130b39863a7937632766394a6434362))).map Grid.toRows)
private def box11175_8_gram16_run0 : Option (Grid 12) := box11175_8_gram16_run0Rows.map Grid.ofRows
private theorem box11175_8_gram16_run0_eq : (box11175_8_gram0_right.bind (run row11175Orientation.signs 19 0xb296b285b673b361b63192b782b5b673b172b27172612130b39863a7937632766394a6434362)) = box11175_8_gram16_run0 := by decide +kernel

private theorem box11175_8_gram16_run : box11175_8_gram0_right.bind (run row11175Orientation.signs 19 0xb296b285b673b361b63192b782b5b673b172b27172612130b39863a7937632766394a6434362) = box11175_8_gram16_run0 :=
  box11175_8_gram16_run0_eq

def box11175_8_gram16 : Tree 12 := .close 19 0xb296b285b673b361b63192b782b5b673b172b27172612130b39863a7937632766394a6434362
private theorem box11175_8_gram16_checked : box11175_8_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_8_gram16_run (by decide +kernel)

def box11175_8_gram0 : Tree 12 := .split 16 0x72b9b28582b5b285b3713210b19782b5b285a3b7b1a782b5b285b1732140b7a9 3 6 (110624088179950) box11175_8_gram1 box11175_8_gram16
private theorem box11175_8_gram0_checked : box11175_8_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_8_start = true :=
  Tree.checkToFrom_split_eq box11175_8_gram0_run box11175_8_gram0_left_eq box11175_8_gram0_right_eq box11175_8_gram1_checked box11175_8_gram16_checked

def box11175_8 : CoherenceTree 12 := .box box11175_8_gram0

theorem box11175_8_checked : box11175_8.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11175_8_gram0)
    box11175_8_start_eq box11175_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

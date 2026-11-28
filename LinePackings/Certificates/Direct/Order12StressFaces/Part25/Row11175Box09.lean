module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11175_9_start : Option (Grid 12) := box11175_9_startRows.map Grid.ofRows
private theorem box11175_9_start_eq : (some (angleStart row11175Pattern row11175Cuts (207112806300908, 207482242207841))) = box11175_9_start := by decide +kernel

private def box11175_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_start.bind (run row11175Orientation.signs 14 0x82b5b28582b5b28582b5b285b371b19791b7b1a782b5b285b173b7a9))).map Grid.toRows)
private def box11175_9_gram0_run0 : Option (Grid 12) := box11175_9_gram0_run0Rows.map Grid.ofRows
private theorem box11175_9_gram0_run0_eq : (box11175_9_start.bind (run row11175Orientation.signs 14 0x82b5b28582b5b28582b5b285b371b19791b7b1a782b5b285b173b7a9)) = box11175_9_gram0_run0 := by decide +kernel

private theorem box11175_9_gram0_run : box11175_9_start.bind (run row11175Orientation.signs 14 0x82b5b28582b5b28582b5b285b371b19791b7b1a782b5b285b173b7a9) = box11175_9_gram0_run0 :=
  box11175_9_gram0_run0_eq

private def box11175_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram0_run0 0 0 3 6 (112535431811584) false).map Grid.toRows)
private def box11175_9_gram0_left : Option (Grid 12) := box11175_9_gram0_leftRows.map Grid.ofRows
private theorem box11175_9_gram0_left_eq : splitChild? row11175Orientation.signs box11175_9_gram0_run0 0 0 3 6 (112535431811584) false = box11175_9_gram0_left := by decide +kernel

private def box11175_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram0_run0 0 0 3 6 (112535431811584) true).map Grid.toRows)
private def box11175_9_gram0_right : Option (Grid 12) := box11175_9_gram0_rightRows.map Grid.ofRows
private theorem box11175_9_gram0_right_eq : splitChild? row11175Orientation.signs box11175_9_gram0_run0 0 0 3 6 (112535431811584) true = box11175_9_gram0_right := by decide +kernel

private theorem box11175_9_gram1_run : box11175_9_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_9_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_9_gram0_left

private def box11175_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram0_left 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11175_9_gram1_left : Option (Grid 12) := box11175_9_gram1_leftRows.map Grid.ofRows
private theorem box11175_9_gram1_left_eq : splitChild? row11175Orientation.signs box11175_9_gram0_left 0 0 3 4 (103172542534525) false = box11175_9_gram1_left := by decide +kernel

private def box11175_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram0_left 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11175_9_gram1_right : Option (Grid 12) := box11175_9_gram1_rightRows.map Grid.ofRows
private theorem box11175_9_gram1_right_eq : splitChild? row11175Orientation.signs box11175_9_gram0_left 0 0 3 4 (103172542534525) true = box11175_9_gram1_right := by decide +kernel

private def box11175_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram1_left.bind (run row11175Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11175_9_gram2_run0 : Option (Grid 12) := box11175_9_gram2_run0Rows.map Grid.ofRows
private theorem box11175_9_gram2_run0_eq : (box11175_9_gram1_left.bind (run row11175Orientation.signs 2 0x32102140)) = box11175_9_gram2_run0 := by decide +kernel

private theorem box11175_9_gram2_run : box11175_9_gram1_left.bind (run row11175Orientation.signs 2 0x32102140) = box11175_9_gram2_run0 :=
  box11175_9_gram2_run0_eq

private def box11175_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram2_run0 0 0 3 6 (67926419336749) false).map Grid.toRows)
private def box11175_9_gram2_left : Option (Grid 12) := box11175_9_gram2_leftRows.map Grid.ofRows
private theorem box11175_9_gram2_left_eq : splitChild? row11175Orientation.signs box11175_9_gram2_run0 0 0 3 6 (67926419336749) false = box11175_9_gram2_left := by decide +kernel

private def box11175_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram2_run0 0 0 3 6 (67926419336749) true).map Grid.toRows)
private def box11175_9_gram2_right : Option (Grid 12) := box11175_9_gram2_rightRows.map Grid.ofRows
private theorem box11175_9_gram2_right_eq : splitChild? row11175Orientation.signs box11175_9_gram2_run0 0 0 3 6 (67926419336749) true = box11175_9_gram2_right := by decide +kernel

private def box11175_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram2_left.bind (run row11175Orientation.signs 1 0xb673))).map Grid.toRows)
private def box11175_9_gram3_run0 : Option (Grid 12) := box11175_9_gram3_run0Rows.map Grid.ofRows
private theorem box11175_9_gram3_run0_eq : (box11175_9_gram2_left.bind (run row11175Orientation.signs 1 0xb673)) = box11175_9_gram3_run0 := by decide +kernel

private theorem box11175_9_gram3_run : box11175_9_gram2_left.bind (run row11175Orientation.signs 1 0xb673) = box11175_9_gram3_run0 :=
  box11175_9_gram3_run0_eq

private def box11175_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram3_run0 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11175_9_gram3_left : Option (Grid 12) := box11175_9_gram3_leftRows.map Grid.ofRows
private theorem box11175_9_gram3_left_eq : splitChild? row11175Orientation.signs box11175_9_gram3_run0 0 0 3 4 (63244974698219) false = box11175_9_gram3_left := by decide +kernel

private def box11175_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram3_run0 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11175_9_gram3_right : Option (Grid 12) := box11175_9_gram3_rightRows.map Grid.ofRows
private theorem box11175_9_gram3_right_eq : splitChild? row11175Orientation.signs box11175_9_gram3_run0 0 0 3 4 (63244974698219) true = box11175_9_gram3_right := by decide +kernel

private theorem box11175_9_gram4_run : box11175_9_gram3_left.bind (run row11175Orientation.signs 0 0x0) = box11175_9_gram3_left :=
  run_from_zero row11175Orientation.signs 0 box11175_9_gram3_left

private def box11175_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram3_left 0 0 3 6 (45621913099331) false).map Grid.toRows)
private def box11175_9_gram4_left : Option (Grid 12) := box11175_9_gram4_leftRows.map Grid.ofRows
private theorem box11175_9_gram4_left_eq : splitChild? row11175Orientation.signs box11175_9_gram3_left 0 0 3 6 (45621913099331) false = box11175_9_gram4_left := by decide +kernel

private def box11175_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram3_left 0 0 3 6 (45621913099331) true).map Grid.toRows)
private def box11175_9_gram4_right : Option (Grid 12) := box11175_9_gram4_rightRows.map Grid.ofRows
private theorem box11175_9_gram4_right_eq : splitChild? row11175Orientation.signs box11175_9_gram3_left 0 0 3 6 (45621913099331) true = box11175_9_gram4_right := by decide +kernel

private def box11175_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram4_left.bind (run row11175Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216332606032326021409364406360326031))).map Grid.toRows)
private def box11175_9_gram5_run0 : Option (Grid 12) := box11175_9_gram5_run0Rows.map Grid.ofRows
private theorem box11175_9_gram5_run0_eq : (box11175_9_gram4_left.bind (run row11175Orientation.signs 32 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216332606032326021409364406360326031)) = box11175_9_gram5_run0 := by decide +kernel

private def box11175_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram5_run0.bind (run row11175Orientation.signs 3 0x216321303210))).map Grid.toRows)
private def box11175_9_gram5_run32 : Option (Grid 12) := box11175_9_gram5_run32Rows.map Grid.ofRows
private theorem box11175_9_gram5_run32_eq : (box11175_9_gram5_run0.bind (run row11175Orientation.signs 3 0x216321303210)) = box11175_9_gram5_run32 := by decide +kernel

private theorem box11175_9_gram5_run : box11175_9_gram4_left.bind (run row11175Orientation.signs 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216332606032326021409364406360326031) = box11175_9_gram5_run32 :=
  run_from_eq row11175Orientation.signs 32 3 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216332606032326021409364406360326031 box11175_9_gram5_run0_eq (box11175_9_gram5_run32_eq)

private def box11175_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram5_run32 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11175_9_gram5_left : Option (Grid 12) := box11175_9_gram5_leftRows.map Grid.ofRows
private theorem box11175_9_gram5_left_eq : splitChild? row11175Orientation.signs box11175_9_gram5_run32 0 0 3 4 (43281190780066) false = box11175_9_gram5_left := by decide +kernel

private def box11175_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram5_run32 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11175_9_gram5_right : Option (Grid 12) := box11175_9_gram5_rightRows.map Grid.ofRows
private theorem box11175_9_gram5_right_eq : splitChild? row11175Orientation.signs box11175_9_gram5_run32 0 0 3 4 (43281190780066) true = box11175_9_gram5_right := by decide +kernel

private def box11175_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram5_left.bind (run row11175Orientation.signs 32 0xb632b671b3713240b176b685b28586948493b67342634063864382436532b371934160313240b198936491648493426371634063914381436143934163414031))).map Grid.toRows)
private def box11175_9_gram6_run0 : Option (Grid 12) := box11175_9_gram6_run0Rows.map Grid.ofRows
private theorem box11175_9_gram6_run0_eq : (box11175_9_gram5_left.bind (run row11175Orientation.signs 32 0xb632b671b3713240b176b685b28586948493b67342634063864382436532b371934160313240b198936491648493426371634063914381436143934163414031)) = box11175_9_gram6_run0 := by decide +kernel

private theorem box11175_9_gram6_run : box11175_9_gram5_left.bind (run row11175Orientation.signs 32 0xb632b671b3713240b176b685b28586948493b67342634063864382436532b371934160313240b198936491648493426371634063914381436143934163414031) = box11175_9_gram6_run0 :=
  box11175_9_gram6_run0_eq

def box11175_9_gram6 : Tree 12 := .close 32 0xb632b671b3713240b176b685b28586948493b67342634063864382436532b371934160313240b198936491648493426371634063914381436143934163414031
private theorem box11175_9_gram6_checked : box11175_9_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11175_9_gram6_run (by decide +kernel)

private def box11175_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram5_right.bind (run row11175Orientation.signs 11 0x82b5b285824384903240849342639043904140313210))).map Grid.toRows)
private def box11175_9_gram7_run0 : Option (Grid 12) := box11175_9_gram7_run0Rows.map Grid.ofRows
private theorem box11175_9_gram7_run0_eq : (box11175_9_gram5_right.bind (run row11175Orientation.signs 11 0x82b5b285824384903240849342639043904140313210)) = box11175_9_gram7_run0 := by decide +kernel

private theorem box11175_9_gram7_run : box11175_9_gram5_right.bind (run row11175Orientation.signs 11 0x82b5b285824384903240849342639043904140313210) = box11175_9_gram7_run0 :=
  box11175_9_gram7_run0_eq

def box11175_9_gram7 : Tree 12 := .close 11 0x82b5b285824384903240849342639043904140313210
private theorem box11175_9_gram7_checked : box11175_9_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram7_run (by decide +kernel)

def box11175_9_gram5 : Tree 12 := .split 35 0x21632130321021632130321021632130321021632130321021632130321021632130321021632130321021632130321021633210216332606032326021409364406360326031 3 4 (43281190780066) box11175_9_gram6 box11175_9_gram7
private theorem box11175_9_gram5_checked : box11175_9_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram5_run box11175_9_gram5_left_eq box11175_9_gram5_right_eq box11175_9_gram6_checked box11175_9_gram7_checked

private def box11175_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram4_right.bind (run row11175Orientation.signs 3 0xb6719364b673))).map Grid.toRows)
private def box11175_9_gram8_run0 : Option (Grid 12) := box11175_9_gram8_run0Rows.map Grid.ofRows
private theorem box11175_9_gram8_run0_eq : (box11175_9_gram4_right.bind (run row11175Orientation.signs 3 0xb6719364b673)) = box11175_9_gram8_run0 := by decide +kernel

private theorem box11175_9_gram8_run : box11175_9_gram4_right.bind (run row11175Orientation.signs 3 0xb6719364b673) = box11175_9_gram8_run0 :=
  box11175_9_gram8_run0_eq

private def box11175_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram8_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11175_9_gram8_left : Option (Grid 12) := box11175_9_gram8_leftRows.map Grid.ofRows
private theorem box11175_9_gram8_left_eq : splitChild? row11175Orientation.signs box11175_9_gram8_run0 0 0 3 4 (43281190780066) false = box11175_9_gram8_left := by decide +kernel

private def box11175_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram8_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11175_9_gram8_right : Option (Grid 12) := box11175_9_gram8_rightRows.map Grid.ofRows
private theorem box11175_9_gram8_right_eq : splitChild? row11175Orientation.signs box11175_9_gram8_run0 0 0 3 4 (43281190780066) true = box11175_9_gram8_right := by decide +kernel

private def box11175_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram8_left.bind (run row11175Orientation.signs 26 0xb972b962b62072b9b09892b7b097b28572638243b671903132608493b173b073706390436031b398936491436143604393414031))).map Grid.toRows)
private def box11175_9_gram9_run0 : Option (Grid 12) := box11175_9_gram9_run0Rows.map Grid.ofRows
private theorem box11175_9_gram9_run0_eq : (box11175_9_gram8_left.bind (run row11175Orientation.signs 26 0xb972b962b62072b9b09892b7b097b28572638243b671903132608493b173b073706390436031b398936491436143604393414031)) = box11175_9_gram9_run0 := by decide +kernel

private theorem box11175_9_gram9_run : box11175_9_gram8_left.bind (run row11175Orientation.signs 26 0xb972b962b62072b9b09892b7b097b28572638243b671903132608493b173b073706390436031b398936491436143604393414031) = box11175_9_gram9_run0 :=
  box11175_9_gram9_run0_eq

def box11175_9_gram9 : Tree 12 := .close 26 0xb972b962b62072b9b09892b7b097b28572638243b671903132608493b173b073706390436031b398936491436143604393414031
private theorem box11175_9_gram9_checked : box11175_9_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box11175_9_gram9_run (by decide +kernel)

private def box11175_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram8_right.bind (run row11175Orientation.signs 12 0x82b5b285b2638243b6526532849032408493904390414031))).map Grid.toRows)
private def box11175_9_gram10_run0 : Option (Grid 12) := box11175_9_gram10_run0Rows.map Grid.ofRows
private theorem box11175_9_gram10_run0_eq : (box11175_9_gram8_right.bind (run row11175Orientation.signs 12 0x82b5b285b2638243b6526532849032408493904390414031)) = box11175_9_gram10_run0 := by decide +kernel

private theorem box11175_9_gram10_run : box11175_9_gram8_right.bind (run row11175Orientation.signs 12 0x82b5b285b2638243b6526532849032408493904390414031) = box11175_9_gram10_run0 :=
  box11175_9_gram10_run0_eq

def box11175_9_gram10 : Tree 12 := .close 12 0x82b5b285b2638243b6526532849032408493904390414031
private theorem box11175_9_gram10_checked : box11175_9_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram10_run (by decide +kernel)

def box11175_9_gram8 : Tree 12 := .split 3 0xb6719364b673 3 4 (43281190780066) box11175_9_gram9 box11175_9_gram10
private theorem box11175_9_gram8_checked : box11175_9_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_9_gram8_run box11175_9_gram8_left_eq box11175_9_gram8_right_eq box11175_9_gram9_checked box11175_9_gram10_checked

def box11175_9_gram4 : Tree 12 := .split 0 0x0 3 6 (45621913099331) box11175_9_gram5 box11175_9_gram8
private theorem box11175_9_gram4_checked : box11175_9_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram4_run box11175_9_gram4_left_eq box11175_9_gram4_right_eq box11175_9_gram5_checked box11175_9_gram8_checked

private def box11175_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram3_right.bind (run row11175Orientation.signs 20 0xb276b285b673824384b2b632b432b37172b992b7b17682b5b685b285826572638652653232404031))).map Grid.toRows)
private def box11175_9_gram11_run0 : Option (Grid 12) := box11175_9_gram11_run0Rows.map Grid.ofRows
private theorem box11175_9_gram11_run0_eq : (box11175_9_gram3_right.bind (run row11175Orientation.signs 20 0xb276b285b673824384b2b632b432b37172b992b7b17682b5b685b285826572638652653232404031)) = box11175_9_gram11_run0 := by decide +kernel

private theorem box11175_9_gram11_run : box11175_9_gram3_right.bind (run row11175Orientation.signs 20 0xb276b285b673824384b2b632b432b37172b992b7b17682b5b685b285826572638652653232404031) = box11175_9_gram11_run0 :=
  box11175_9_gram11_run0_eq

def box11175_9_gram11 : Tree 12 := .close 20 0xb276b285b673824384b2b632b432b37172b992b7b17682b5b685b285826572638652653232404031
private theorem box11175_9_gram11_checked : box11175_9_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram11_run (by decide +kernel)

def box11175_9_gram3 : Tree 12 := .split 1 0xb673 3 4 (63244974698219) box11175_9_gram4 box11175_9_gram11
private theorem box11175_9_gram3_checked : box11175_9_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram3_run box11175_9_gram3_left_eq box11175_9_gram3_right_eq box11175_9_gram4_checked box11175_9_gram11_checked

private theorem box11175_9_gram12_run : box11175_9_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_9_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_9_gram2_right

private def box11175_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11175_9_gram12_left : Option (Grid 12) := box11175_9_gram12_leftRows.map Grid.ofRows
private theorem box11175_9_gram12_left_eq : splitChild? row11175Orientation.signs box11175_9_gram2_right 0 0 3 4 (63244974698219) false = box11175_9_gram12_left := by decide +kernel

private def box11175_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11175_9_gram12_right : Option (Grid 12) := box11175_9_gram12_rightRows.map Grid.ofRows
private theorem box11175_9_gram12_right_eq : splitChild? row11175Orientation.signs box11175_9_gram2_right 0 0 3 4 (63244974698219) true = box11175_9_gram12_right := by decide +kernel

private def box11175_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram12_left.bind (run row11175Orientation.signs 7 0xa3b7b17332402140b39893644031))).map Grid.toRows)
private def box11175_9_gram13_run0 : Option (Grid 12) := box11175_9_gram13_run0Rows.map Grid.ofRows
private theorem box11175_9_gram13_run0_eq : (box11175_9_gram12_left.bind (run row11175Orientation.signs 7 0xa3b7b17332402140b39893644031)) = box11175_9_gram13_run0 := by decide +kernel

private theorem box11175_9_gram13_run : box11175_9_gram12_left.bind (run row11175Orientation.signs 7 0xa3b7b17332402140b39893644031) = box11175_9_gram13_run0 :=
  box11175_9_gram13_run0_eq

private def box11175_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram13_run0 0 0 3 6 (90230925574166) false).map Grid.toRows)
private def box11175_9_gram13_left : Option (Grid 12) := box11175_9_gram13_leftRows.map Grid.ofRows
private theorem box11175_9_gram13_left_eq : splitChild? row11175Orientation.signs box11175_9_gram13_run0 0 0 3 6 (90230925574166) false = box11175_9_gram13_left := by decide +kernel

private def box11175_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram13_run0 0 0 3 6 (90230925574166) true).map Grid.toRows)
private def box11175_9_gram13_right : Option (Grid 12) := box11175_9_gram13_rightRows.map Grid.ofRows
private theorem box11175_9_gram13_right_eq : splitChild? row11175Orientation.signs box11175_9_gram13_run0 0 0 3 6 (90230925574166) true = box11175_9_gram13_right := by decide +kernel

private def box11175_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram13_left.bind (run row11175Orientation.signs 12 0x72b982b5b285b27172b982b5b285b27172b982b5b2717263))).map Grid.toRows)
private def box11175_9_gram14_run0 : Option (Grid 12) := box11175_9_gram14_run0Rows.map Grid.ofRows
private theorem box11175_9_gram14_run0_eq : (box11175_9_gram13_left.bind (run row11175Orientation.signs 12 0x72b982b5b285b27172b982b5b285b27172b982b5b2717263)) = box11175_9_gram14_run0 := by decide +kernel

private theorem box11175_9_gram14_run : box11175_9_gram13_left.bind (run row11175Orientation.signs 12 0x72b982b5b285b27172b982b5b285b27172b982b5b2717263) = box11175_9_gram14_run0 :=
  box11175_9_gram14_run0_eq

private def box11175_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram14_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11175_9_gram14_left : Option (Grid 12) := box11175_9_gram14_leftRows.map Grid.ofRows
private theorem box11175_9_gram14_left_eq : splitChild? row11175Orientation.signs box11175_9_gram14_run0 0 0 3 4 (43281190780066) false = box11175_9_gram14_left := by decide +kernel

private def box11175_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_9_gram14_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11175_9_gram14_right : Option (Grid 12) := box11175_9_gram14_rightRows.map Grid.ofRows
private theorem box11175_9_gram14_right_eq : splitChild? row11175Orientation.signs box11175_9_gram14_run0 0 0 3 4 (43281190780066) true = box11175_9_gram14_right := by decide +kernel

private def box11175_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram14_left.bind (run row11175Orientation.signs 30 0xb29792b6928682b5b28586438243b671b271213072b992b782b5b28532848493b673b1737263b643b2713240214072b9b39882b5b2859364b2714031))).map Grid.toRows)
private def box11175_9_gram15_run0 : Option (Grid 12) := box11175_9_gram15_run0Rows.map Grid.ofRows
private theorem box11175_9_gram15_run0_eq : (box11175_9_gram14_left.bind (run row11175Orientation.signs 30 0xb29792b6928682b5b28586438243b671b271213072b992b782b5b28532848493b673b1737263b643b2713240214072b9b39882b5b2859364b2714031)) = box11175_9_gram15_run0 := by decide +kernel

private theorem box11175_9_gram15_run : box11175_9_gram14_left.bind (run row11175Orientation.signs 30 0xb29792b6928682b5b28586438243b671b271213072b992b782b5b28532848493b673b1737263b643b2713240214072b9b39882b5b2859364b2714031) = box11175_9_gram15_run0 :=
  box11175_9_gram15_run0_eq

def box11175_9_gram15 : Tree 12 := .close 30 0xb29792b6928682b5b28586438243b671b271213072b992b782b5b28532848493b673b1737263b643b2713240214072b9b39882b5b2859364b2714031
private theorem box11175_9_gram15_checked : box11175_9_gram15.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box11175_9_gram15_run (by decide +kernel)

private def box11175_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram14_right.bind (run row11175Orientation.signs 8 0x42838453843254323240542050434031))).map Grid.toRows)
private def box11175_9_gram16_run0 : Option (Grid 12) := box11175_9_gram16_run0Rows.map Grid.ofRows
private theorem box11175_9_gram16_run0_eq : (box11175_9_gram14_right.bind (run row11175Orientation.signs 8 0x42838453843254323240542050434031)) = box11175_9_gram16_run0 := by decide +kernel

private theorem box11175_9_gram16_run : box11175_9_gram14_right.bind (run row11175Orientation.signs 8 0x42838453843254323240542050434031) = box11175_9_gram16_run0 :=
  box11175_9_gram16_run0_eq

def box11175_9_gram16 : Tree 12 := .close 8 0x42838453843254323240542050434031
private theorem box11175_9_gram16_checked : box11175_9_gram16.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram16_run (by decide +kernel)

def box11175_9_gram14 : Tree 12 := .split 12 0x72b982b5b285b27172b982b5b285b27172b982b5b2717263 3 4 (43281190780066) box11175_9_gram15 box11175_9_gram16
private theorem box11175_9_gram14_checked : box11175_9_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram14_run box11175_9_gram14_left_eq box11175_9_gram14_right_eq box11175_9_gram15_checked box11175_9_gram16_checked

private def box11175_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram13_right.bind (run row11175Orientation.signs 20 0xb29792b6928682b5b285b673b361b29682b5b673b643b271b39892b7b3a7a37693647263a6438631))).map Grid.toRows)
private def box11175_9_gram17_run0 : Option (Grid 12) := box11175_9_gram17_run0Rows.map Grid.ofRows
private theorem box11175_9_gram17_run0_eq : (box11175_9_gram13_right.bind (run row11175Orientation.signs 20 0xb29792b6928682b5b285b673b361b29682b5b673b643b271b39892b7b3a7a37693647263a6438631)) = box11175_9_gram17_run0 := by decide +kernel

private theorem box11175_9_gram17_run : box11175_9_gram13_right.bind (run row11175Orientation.signs 20 0xb29792b6928682b5b285b673b361b29682b5b673b643b271b39892b7b3a7a37693647263a6438631) = box11175_9_gram17_run0 :=
  box11175_9_gram17_run0_eq

def box11175_9_gram17 : Tree 12 := .close 20 0xb29792b6928682b5b285b673b361b29682b5b673b643b271b39892b7b3a7a37693647263a6438631
private theorem box11175_9_gram17_checked : box11175_9_gram17.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram17_run (by decide +kernel)

def box11175_9_gram13 : Tree 12 := .split 7 0xa3b7b17332402140b39893644031 3 6 (90230925574166) box11175_9_gram14 box11175_9_gram17
private theorem box11175_9_gram13_checked : box11175_9_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram13_run box11175_9_gram13_left_eq box11175_9_gram13_right_eq box11175_9_gram14_checked box11175_9_gram17_checked

private def box11175_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram12_right.bind (run row11175Orientation.signs 8 0xb297b285726392438240324093644031))).map Grid.toRows)
private def box11175_9_gram18_run0 : Option (Grid 12) := box11175_9_gram18_run0Rows.map Grid.ofRows
private theorem box11175_9_gram18_run0_eq : (box11175_9_gram12_right.bind (run row11175Orientation.signs 8 0xb297b285726392438240324093644031)) = box11175_9_gram18_run0 := by decide +kernel

private theorem box11175_9_gram18_run : box11175_9_gram12_right.bind (run row11175Orientation.signs 8 0xb297b285726392438240324093644031) = box11175_9_gram18_run0 :=
  box11175_9_gram18_run0_eq

def box11175_9_gram18 : Tree 12 := .close 8 0xb297b285726392438240324093644031
private theorem box11175_9_gram18_checked : box11175_9_gram18.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram18_run (by decide +kernel)

def box11175_9_gram12 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11175_9_gram13 box11175_9_gram18
private theorem box11175_9_gram12_checked : box11175_9_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_9_gram12_run box11175_9_gram12_left_eq box11175_9_gram12_right_eq box11175_9_gram13_checked box11175_9_gram18_checked

def box11175_9_gram2 : Tree 12 := .split 2 0x32102140 3 6 (67926419336749) box11175_9_gram3 box11175_9_gram12
private theorem box11175_9_gram2_checked : box11175_9_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram2_run box11175_9_gram2_left_eq box11175_9_gram2_right_eq box11175_9_gram3_checked box11175_9_gram12_checked

private def box11175_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_9_gram19_run0 : Option (Grid 12) := box11175_9_gram19_run0Rows.map Grid.ofRows
private theorem box11175_9_gram19_run0_eq : (box11175_9_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_9_gram19_run0 := by decide +kernel

private theorem box11175_9_gram19_run : box11175_9_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_9_gram19_run0 :=
  box11175_9_gram19_run0_eq

def box11175_9_gram19 : Tree 12 := .close 1 0x3041
private theorem box11175_9_gram19_checked : box11175_9_gram19.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram19_run (by decide +kernel)

def box11175_9_gram1 : Tree 12 := .split 0 0x0 3 4 (103172542534525) box11175_9_gram2 box11175_9_gram19
private theorem box11175_9_gram1_checked : box11175_9_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_9_gram1_run box11175_9_gram1_left_eq box11175_9_gram1_right_eq box11175_9_gram2_checked box11175_9_gram19_checked

private def box11175_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_9_gram0_right.bind (run row11175Orientation.signs 5 0x63a7a643a3b7b3989376))).map Grid.toRows)
private def box11175_9_gram20_run0 : Option (Grid 12) := box11175_9_gram20_run0Rows.map Grid.ofRows
private theorem box11175_9_gram20_run0_eq : (box11175_9_gram0_right.bind (run row11175Orientation.signs 5 0x63a7a643a3b7b3989376)) = box11175_9_gram20_run0 := by decide +kernel

private theorem box11175_9_gram20_run : box11175_9_gram0_right.bind (run row11175Orientation.signs 5 0x63a7a643a3b7b3989376) = box11175_9_gram20_run0 :=
  box11175_9_gram20_run0_eq

def box11175_9_gram20 : Tree 12 := .close 5 0x63a7a643a3b7b3989376
private theorem box11175_9_gram20_checked : box11175_9_gram20.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_9_gram20_run (by decide +kernel)

def box11175_9_gram0 : Tree 12 := .split 14 0x82b5b28582b5b28582b5b285b371b19791b7b1a782b5b285b173b7a9 3 6 (112535431811584) box11175_9_gram1 box11175_9_gram20
private theorem box11175_9_gram0_checked : box11175_9_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_9_start = true :=
  Tree.checkToFrom_split_eq box11175_9_gram0_run box11175_9_gram0_left_eq box11175_9_gram0_right_eq box11175_9_gram1_checked box11175_9_gram20_checked

def box11175_9 : CoherenceTree 12 := .box box11175_9_gram0

theorem box11175_9_checked : box11175_9.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11175_9_gram0)
    box11175_9_start_eq box11175_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

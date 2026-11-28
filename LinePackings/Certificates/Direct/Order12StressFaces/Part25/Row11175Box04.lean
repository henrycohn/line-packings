module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11175_4_start : Option (Grid 12) := box11175_4_startRows.map Grid.ofRows
private theorem box11175_4_start_eq : (some (angleStart row11175Pattern row11175Cuts (205265626766245, 205635062673177))) = box11175_4_start := by decide +kernel

private def box11175_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_start.bind (run row11175Orientation.signs 14 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b17387b9b7a9))).map Grid.toRows)
private def box11175_4_gram0_run0 : Option (Grid 12) := box11175_4_gram0_run0Rows.map Grid.ofRows
private theorem box11175_4_gram0_run0_eq : (box11175_4_start.bind (run row11175Orientation.signs 14 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b17387b9b7a9)) = box11175_4_gram0_run0 := by decide +kernel

private theorem box11175_4_gram0_run : box11175_4_start.bind (run row11175Orientation.signs 14 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b17387b9b7a9) = box11175_4_gram0_run0 :=
  box11175_4_gram0_run0_eq

private def box11175_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram0_run0 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11175_4_gram0_left : Option (Grid 12) := box11175_4_gram0_leftRows.map Grid.ofRows
private theorem box11175_4_gram0_left_eq : splitChild? row11175Orientation.signs box11175_4_gram0_run0 0 0 3 4 (100681131799397) false = box11175_4_gram0_left := by decide +kernel

private def box11175_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram0_run0 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11175_4_gram0_right : Option (Grid 12) := box11175_4_gram0_rightRows.map Grid.ofRows
private theorem box11175_4_gram0_right_eq : splitChild? row11175Orientation.signs box11175_4_gram0_run0 0 0 3 4 (100681131799397) true = box11175_4_gram0_right := by decide +kernel

private def box11175_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11175_4_gram1_run0 : Option (Grid 12) := box11175_4_gram1_run0Rows.map Grid.ofRows
private theorem box11175_4_gram1_run0_eq : (box11175_4_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031)) = box11175_4_gram1_run0 := by decide +kernel

private theorem box11175_4_gram1_run : box11175_4_gram0_left.bind (run row11175Orientation.signs 3 0x321021404031) = box11175_4_gram1_run0 :=
  box11175_4_gram1_run0_eq

private def box11175_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram1_run0 0 0 3 6 (93727787964406) false).map Grid.toRows)
private def box11175_4_gram1_left : Option (Grid 12) := box11175_4_gram1_leftRows.map Grid.ofRows
private theorem box11175_4_gram1_left_eq : splitChild? row11175Orientation.signs box11175_4_gram1_run0 0 0 3 6 (93727787964406) false = box11175_4_gram1_left := by decide +kernel

private def box11175_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram1_run0 0 0 3 6 (93727787964406) true).map Grid.toRows)
private def box11175_4_gram1_right : Option (Grid 12) := box11175_4_gram1_rightRows.map Grid.ofRows
private theorem box11175_4_gram1_right_eq : splitChild? row11175Orientation.signs box11175_4_gram1_run0 0 0 3 6 (93727787964406) true = box11175_4_gram1_right := by decide +kernel

private theorem box11175_4_gram2_run : box11175_4_gram1_left.bind (run row11175Orientation.signs 0 0x0) = box11175_4_gram1_left :=
  run_from_zero row11175Orientation.signs 0 box11175_4_gram1_left

private def box11175_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram1_left 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11175_4_gram2_left : Option (Grid 12) := box11175_4_gram2_leftRows.map Grid.ofRows
private theorem box11175_4_gram2_left_eq : splitChild? row11175Orientation.signs box11175_4_gram1_left 0 0 3 4 (59293035863653) false = box11175_4_gram2_left := by decide +kernel

private def box11175_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram1_left 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11175_4_gram2_right : Option (Grid 12) := box11175_4_gram2_rightRows.map Grid.ofRows
private theorem box11175_4_gram2_right_eq : splitChild? row11175Orientation.signs box11175_4_gram1_left 0 0 3 4 (59293035863653) true = box11175_4_gram2_right := by decide +kernel

private def box11175_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram2_left.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_4_gram3_run0 : Option (Grid 12) := box11175_4_gram3_run0Rows.map Grid.ofRows
private theorem box11175_4_gram3_run0_eq : (box11175_4_gram2_left.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_4_gram3_run0 := by decide +kernel

private theorem box11175_4_gram3_run : box11175_4_gram2_left.bind (run row11175Orientation.signs 2 0x32404031) = box11175_4_gram3_run0 :=
  box11175_4_gram3_run0_eq

private def box11175_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram3_run0 0 0 3 6 (55816363946158) false).map Grid.toRows)
private def box11175_4_gram3_left : Option (Grid 12) := box11175_4_gram3_leftRows.map Grid.ofRows
private theorem box11175_4_gram3_left_eq : splitChild? row11175Orientation.signs box11175_4_gram3_run0 0 0 3 6 (55816363946158) false = box11175_4_gram3_left := by decide +kernel

private def box11175_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram3_run0 0 0 3 6 (55816363946158) true).map Grid.toRows)
private def box11175_4_gram3_right : Option (Grid 12) := box11175_4_gram3_rightRows.map Grid.ofRows
private theorem box11175_4_gram3_right_eq : splitChild? row11175Orientation.signs box11175_4_gram3_run0 0 0 3 6 (55816363946158) true = box11175_4_gram3_right := by decide +kernel

private def box11175_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram3_left.bind (run row11175Orientation.signs 3 0xb6719364b673))).map Grid.toRows)
private def box11175_4_gram4_run0 : Option (Grid 12) := box11175_4_gram4_run0Rows.map Grid.ofRows
private theorem box11175_4_gram4_run0_eq : (box11175_4_gram3_left.bind (run row11175Orientation.signs 3 0xb6719364b673)) = box11175_4_gram4_run0 := by decide +kernel

private theorem box11175_4_gram4_run : box11175_4_gram3_left.bind (run row11175Orientation.signs 3 0xb6719364b673) = box11175_4_gram4_run0 :=
  box11175_4_gram4_run0_eq

private def box11175_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram4_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11175_4_gram4_left : Option (Grid 12) := box11175_4_gram4_leftRows.map Grid.ofRows
private theorem box11175_4_gram4_left_eq : splitChild? row11175Orientation.signs box11175_4_gram4_run0 0 0 3 4 (38598987895781) false = box11175_4_gram4_left := by decide +kernel

private def box11175_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_4_gram4_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11175_4_gram4_right : Option (Grid 12) := box11175_4_gram4_rightRows.map Grid.ofRows
private theorem box11175_4_gram4_right_eq : splitChild? row11175Orientation.signs box11175_4_gram4_run0 0 0 3 4 (38598987895781) true = box11175_4_gram4_right := by decide +kernel

private def box11175_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram4_left.bind (run row11175Orientation.signs 12 0x421021b7b285726321638243324084934263934163414031))).map Grid.toRows)
private def box11175_4_gram5_run0 : Option (Grid 12) := box11175_4_gram5_run0Rows.map Grid.ofRows
private theorem box11175_4_gram5_run0_eq : (box11175_4_gram4_left.bind (run row11175Orientation.signs 12 0x421021b7b285726321638243324084934263934163414031)) = box11175_4_gram5_run0 := by decide +kernel

private theorem box11175_4_gram5_run : box11175_4_gram4_left.bind (run row11175Orientation.signs 12 0x421021b7b285726321638243324084934263934163414031) = box11175_4_gram5_run0 :=
  box11175_4_gram5_run0_eq

def box11175_4_gram5 : Tree 12 := .close 12 0x421021b7b285726321638243324084934263934163414031
private theorem box11175_4_gram5_checked : box11175_4_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11175_4_gram5_run (by decide +kernel)

private def box11175_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram4_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031))).map Grid.toRows)
private def box11175_4_gram6_run0 : Option (Grid 12) := box11175_4_gram6_run0Rows.map Grid.ofRows
private theorem box11175_4_gram6_run0_eq : (box11175_4_gram4_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031)) = box11175_4_gram6_run0 := by decide +kernel

private theorem box11175_4_gram6_run : box11175_4_gram4_right.bind (run row11175Orientation.signs 5 0xb653b652653232404031) = box11175_4_gram6_run0 :=
  box11175_4_gram6_run0_eq

def box11175_4_gram6 : Tree 12 := .close 5 0xb653b652653232404031
private theorem box11175_4_gram6_checked : box11175_4_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11175_4_gram6_run (by decide +kernel)

def box11175_4_gram4 : Tree 12 := .split 3 0xb6719364b673 3 4 (38598987895781) box11175_4_gram5 box11175_4_gram6
private theorem box11175_4_gram4_checked : box11175_4_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_4_gram4_run box11175_4_gram4_left_eq box11175_4_gram4_right_eq box11175_4_gram5_checked box11175_4_gram6_checked

private def box11175_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram3_right.bind (run row11175Orientation.signs 9 0x31203276217672b992b7b28582b5b2717263))).map Grid.toRows)
private def box11175_4_gram7_run0 : Option (Grid 12) := box11175_4_gram7_run0Rows.map Grid.ofRows
private theorem box11175_4_gram7_run0_eq : (box11175_4_gram3_right.bind (run row11175Orientation.signs 9 0x31203276217672b992b7b28582b5b2717263)) = box11175_4_gram7_run0 := by decide +kernel

private theorem box11175_4_gram7_run : box11175_4_gram3_right.bind (run row11175Orientation.signs 9 0x31203276217672b992b7b28582b5b2717263) = box11175_4_gram7_run0 :=
  box11175_4_gram7_run0_eq

def box11175_4_gram7 : Tree 12 := .close 9 0x31203276217672b992b7b28582b5b2717263
private theorem box11175_4_gram7_checked : box11175_4_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_4_gram7_run (by decide +kernel)

def box11175_4_gram3 : Tree 12 := .split 2 0x32404031 3 6 (55816363946158) box11175_4_gram4 box11175_4_gram7
private theorem box11175_4_gram3_checked : box11175_4_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_4_gram3_run box11175_4_gram3_left_eq box11175_4_gram3_right_eq box11175_4_gram4_checked box11175_4_gram7_checked

private def box11175_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram2_right.bind (run row11175Orientation.signs 8 0x312021b7b28572632143824032404031))).map Grid.toRows)
private def box11175_4_gram8_run0 : Option (Grid 12) := box11175_4_gram8_run0Rows.map Grid.ofRows
private theorem box11175_4_gram8_run0_eq : (box11175_4_gram2_right.bind (run row11175Orientation.signs 8 0x312021b7b28572632143824032404031)) = box11175_4_gram8_run0 := by decide +kernel

private theorem box11175_4_gram8_run : box11175_4_gram2_right.bind (run row11175Orientation.signs 8 0x312021b7b28572632143824032404031) = box11175_4_gram8_run0 :=
  box11175_4_gram8_run0_eq

def box11175_4_gram8 : Tree 12 := .close 8 0x312021b7b28572632143824032404031
private theorem box11175_4_gram8_checked : box11175_4_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11175_4_gram8_run (by decide +kernel)

def box11175_4_gram2 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11175_4_gram3 box11175_4_gram8
private theorem box11175_4_gram2_checked : box11175_4_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_4_gram2_run box11175_4_gram2_left_eq box11175_4_gram2_right_eq box11175_4_gram3_checked box11175_4_gram8_checked

private def box11175_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram1_right.bind (run row11175Orientation.signs 9 0x218782b587b281b2b172b271726121303276))).map Grid.toRows)
private def box11175_4_gram9_run0 : Option (Grid 12) := box11175_4_gram9_run0Rows.map Grid.ofRows
private theorem box11175_4_gram9_run0_eq : (box11175_4_gram1_right.bind (run row11175Orientation.signs 9 0x218782b587b281b2b172b271726121303276)) = box11175_4_gram9_run0 := by decide +kernel

private theorem box11175_4_gram9_run : box11175_4_gram1_right.bind (run row11175Orientation.signs 9 0x218782b587b281b2b172b271726121303276) = box11175_4_gram9_run0 :=
  box11175_4_gram9_run0_eq

def box11175_4_gram9 : Tree 12 := .close 9 0x218782b587b281b2b172b271726121303276
private theorem box11175_4_gram9_checked : box11175_4_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_4_gram9_run (by decide +kernel)

def box11175_4_gram1 : Tree 12 := .split 3 0x321021404031 3 6 (93727787964406) box11175_4_gram2 box11175_4_gram9
private theorem box11175_4_gram1_checked : box11175_4_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_4_gram1_run box11175_4_gram1_left_eq box11175_4_gram1_right_eq box11175_4_gram2_checked box11175_4_gram9_checked

private def box11175_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_4_gram0_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_4_gram10_run0 : Option (Grid 12) := box11175_4_gram10_run0Rows.map Grid.ofRows
private theorem box11175_4_gram10_run0_eq : (box11175_4_gram0_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_4_gram10_run0 := by decide +kernel

private theorem box11175_4_gram10_run : box11175_4_gram0_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_4_gram10_run0 :=
  box11175_4_gram10_run0_eq

def box11175_4_gram10 : Tree 12 := .close 1 0x3041
private theorem box11175_4_gram10_checked : box11175_4_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_4_gram10_run (by decide +kernel)

def box11175_4_gram0 : Tree 12 := .split 14 0x72b9b28582b5b285b371b19782b5b285b1a782b5b285b17387b9b7a9 3 4 (100681131799397) box11175_4_gram1 box11175_4_gram10
private theorem box11175_4_gram0_checked : box11175_4_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_4_start = true :=
  Tree.checkToFrom_split_eq box11175_4_gram0_run box11175_4_gram0_left_eq box11175_4_gram0_right_eq box11175_4_gram1_checked box11175_4_gram10_checked

def box11175_4 : CoherenceTree 12 := .box box11175_4_gram0

theorem box11175_4_checked : box11175_4.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11175_4_gram0)
    box11175_4_start_eq box11175_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

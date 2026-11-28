module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10627_12_start : Option (Grid 12) := box10627_12_startRows.map Grid.ofRows
private theorem box10627_12_start_eq : (some (angleStart row10627Pattern row10627Cuts (208959985835573, 209329421742506))) = box10627_12_start := by decide +kernel

private def box10627_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_start.bind (run row10627Orientation.signs 15 0x5062a0526052321085baa2b5ba855062605250626052a083506260522130))).map Grid.toRows)
private def box10627_12_gram0_run0 : Option (Grid 12) := box10627_12_gram0_run0Rows.map Grid.ofRows
private theorem box10627_12_gram0_run0_eq : (box10627_12_start.bind (run row10627Orientation.signs 15 0x5062a0526052321085baa2b5ba855062605250626052a083506260522130)) = box10627_12_gram0_run0 := by decide +kernel

private theorem box10627_12_gram0_run : box10627_12_start.bind (run row10627Orientation.signs 15 0x5062a0526052321085baa2b5ba855062605250626052a083506260522130) = box10627_12_gram0_run0 :=
  box10627_12_gram0_run0_eq

private def box10627_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram0_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
private def box10627_12_gram0_left : Option (Grid 12) := box10627_12_gram0_leftRows.map Grid.ofRows
private theorem box10627_12_gram0_left_eq : splitChild? row10627Orientation.signs box10627_12_gram0_run0 0 0 4 6 (-119053892000608) false = box10627_12_gram0_left := by decide +kernel

private def box10627_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram0_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
private def box10627_12_gram0_right : Option (Grid 12) := box10627_12_gram0_rightRows.map Grid.ofRows
private theorem box10627_12_gram0_right_eq : splitChild? row10627Orientation.signs box10627_12_gram0_run0 0 0 4 6 (-119053892000608) true = box10627_12_gram0_right := by decide +kernel

private def box10627_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram0_left.bind (run row10627Orientation.signs 32 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b55062a0526052438060a885b686b5a2b5ba855062a0524031438060a885b686b585b686b5a2b5ba85a0524031438085b686b5a2b5ba854371403185b674a686a4))).map Grid.toRows)
private def box10627_12_gram1_run0 : Option (Grid 12) := box10627_12_gram1_run0Rows.map Grid.ofRows
private theorem box10627_12_gram1_run0_eq : (box10627_12_gram0_left.bind (run row10627Orientation.signs 32 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b55062a0526052438060a885b686b5a2b5ba855062a0524031438060a885b686b585b686b5a2b5ba85a0524031438085b686b5a2b5ba854371403185b674a686a4)) = box10627_12_gram1_run0 := by decide +kernel

private def box10627_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram1_run0.bind (run row10627Orientation.signs 16 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b5))).map Grid.toRows)
private def box10627_12_gram1_run32 : Option (Grid 12) := box10627_12_gram1_run32Rows.map Grid.ofRows
private theorem box10627_12_gram1_run32_eq : (box10627_12_gram1_run0.bind (run row10627Orientation.signs 16 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b5)) = box10627_12_gram1_run32 := by decide +kernel

private theorem box10627_12_gram1_run : box10627_12_gram0_left.bind (run row10627Orientation.signs 48 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b55062a0526052438060a885b686b5a2b5ba855062a0524031438060a885b686b585b686b5a2b5ba85a0524031438085b686b5a2b5ba854371403185b674a686a4) = box10627_12_gram1_run32 :=
  run_from_eq row10627Orientation.signs 32 16 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b55062a0526052438060a885b686b5a2b5ba855062a0524031438060a885b686b585b686b5a2b5ba85a0524031438085b686b5a2b5ba854371403185b674a686a4 box10627_12_gram1_run0_eq (box10627_12_gram1_run32_eq)

def box10627_12_gram1 : Tree 12 := .close 48 0x508686b5605285608650854054b686b550626052403164a060a885b6a08686b55062a0526052438060a885b686b5a2b5ba855062a0524031438060a885b686b585b686b5a2b5ba85a0524031438085b686b5a2b5ba854371403185b674a686a4
private theorem box10627_12_gram1_checked : box10627_12_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box10627_12_gram1_run (by decide +kernel)

private def box10627_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram0_right.bind (run row10627Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10627_12_gram2_run0 : Option (Grid 12) := box10627_12_gram2_run0Rows.map Grid.ofRows
private theorem box10627_12_gram2_run0_eq : (box10627_12_gram0_right.bind (run row10627Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804031)) = box10627_12_gram2_run0 := by decide +kernel

private theorem box10627_12_gram2_run : box10627_12_gram0_right.bind (run row10627Orientation.signs 27 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804031) = box10627_12_gram2_run0 :=
  box10627_12_gram2_run0_eq

private def box10627_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram2_run0 0 0 4 5 (102001286662301) false).map Grid.toRows)
private def box10627_12_gram2_left : Option (Grid 12) := box10627_12_gram2_leftRows.map Grid.ofRows
private theorem box10627_12_gram2_left_eq : splitChild? row10627Orientation.signs box10627_12_gram2_run0 0 0 4 5 (102001286662301) false = box10627_12_gram2_left := by decide +kernel

private def box10627_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram2_run0 0 0 4 5 (102001286662301) true).map Grid.toRows)
private def box10627_12_gram2_right : Option (Grid 12) := box10627_12_gram2_rightRows.map Grid.ofRows
private theorem box10627_12_gram2_right_eq : splitChild? row10627Orientation.signs box10627_12_gram2_run0 0 0 4 5 (102001286662301) true = box10627_12_gram2_right := by decide +kernel

private def box10627_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram2_left.bind (run row10627Orientation.signs 8 0x40314310403143804310403143804310))).map Grid.toRows)
private def box10627_12_gram3_run0 : Option (Grid 12) := box10627_12_gram3_run0Rows.map Grid.ofRows
private theorem box10627_12_gram3_run0_eq : (box10627_12_gram2_left.bind (run row10627Orientation.signs 8 0x40314310403143804310403143804310)) = box10627_12_gram3_run0 := by decide +kernel

private theorem box10627_12_gram3_run : box10627_12_gram2_left.bind (run row10627Orientation.signs 8 0x40314310403143804310403143804310) = box10627_12_gram3_run0 :=
  box10627_12_gram3_run0_eq

private def box10627_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram3_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box10627_12_gram3_left : Option (Grid 12) := box10627_12_gram3_leftRows.map Grid.ofRows
private theorem box10627_12_gram3_left_eq : splitChild? row10627Orientation.signs box10627_12_gram3_run0 0 0 4 6 (-73916127129659) false = box10627_12_gram3_left := by decide +kernel

private def box10627_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram3_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box10627_12_gram3_right : Option (Grid 12) := box10627_12_gram3_rightRows.map Grid.ofRows
private theorem box10627_12_gram3_right_eq : splitChild? row10627Orientation.signs box10627_12_gram3_run0 0 0 4 6 (-73916127129659) true = box10627_12_gram3_right := by decide +kernel

private theorem box10627_12_gram4_run : box10627_12_gram3_left.bind (run row10627Orientation.signs 0 0x0) = box10627_12_gram3_left :=
  run_from_zero row10627Orientation.signs 0 box10627_12_gram3_left

private def box10627_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram3_left 0 0 4 5 (65389824460505) false).map Grid.toRows)
private def box10627_12_gram4_left : Option (Grid 12) := box10627_12_gram4_leftRows.map Grid.ofRows
private theorem box10627_12_gram4_left_eq : splitChild? row10627Orientation.signs box10627_12_gram3_left 0 0 4 5 (65389824460505) false = box10627_12_gram4_left := by decide +kernel

private def box10627_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_12_gram3_left 0 0 4 5 (65389824460505) true).map Grid.toRows)
private def box10627_12_gram4_right : Option (Grid 12) := box10627_12_gram4_rightRows.map Grid.ofRows
private theorem box10627_12_gram4_right_eq : splitChild? row10627Orientation.signs box10627_12_gram3_left 0 0 4 5 (65389824460505) true = box10627_12_gram4_right := by decide +kernel

private def box10627_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram4_left.bind (run row10627Orientation.signs 15 0x508480545062605285b686b56084506286a085ba60a886b5ba85a0548540))).map Grid.toRows)
private def box10627_12_gram5_run0 : Option (Grid 12) := box10627_12_gram5_run0Rows.map Grid.ofRows
private theorem box10627_12_gram5_run0_eq : (box10627_12_gram4_left.bind (run row10627Orientation.signs 15 0x508480545062605285b686b56084506286a085ba60a886b5ba85a0548540)) = box10627_12_gram5_run0 := by decide +kernel

private theorem box10627_12_gram5_run : box10627_12_gram4_left.bind (run row10627Orientation.signs 15 0x508480545062605285b686b56084506286a085ba60a886b5ba85a0548540) = box10627_12_gram5_run0 :=
  box10627_12_gram5_run0_eq

def box10627_12_gram5 : Tree 12 := .close 15 0x508480545062605285b686b56084506286a085ba60a886b5ba85a0548540
private theorem box10627_12_gram5_checked : box10627_12_gram5.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10627_12_gram5_run (by decide +kernel)

private def box10627_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram4_right.bind (run row10627Orientation.signs 22 0x408686b540856084506260a885b686b585b686406052504286a042a5a05260525042a2b542a5ba8542658594))).map Grid.toRows)
private def box10627_12_gram6_run0 : Option (Grid 12) := box10627_12_gram6_run0Rows.map Grid.ofRows
private theorem box10627_12_gram6_run0_eq : (box10627_12_gram4_right.bind (run row10627Orientation.signs 22 0x408686b540856084506260a885b686b585b686406052504286a042a5a05260525042a2b542a5ba8542658594)) = box10627_12_gram6_run0 := by decide +kernel

private theorem box10627_12_gram6_run : box10627_12_gram4_right.bind (run row10627Orientation.signs 22 0x408686b540856084506260a885b686b585b686406052504286a042a5a05260525042a2b542a5ba8542658594) = box10627_12_gram6_run0 :=
  box10627_12_gram6_run0_eq

def box10627_12_gram6 : Tree 12 := .close 22 0x408686b540856084506260a885b686b585b686406052504286a042a5a05260525042a2b542a5ba8542658594
private theorem box10627_12_gram6_checked : box10627_12_gram6.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10627_12_gram6_run (by decide +kernel)

def box10627_12_gram4 : Tree 12 := .split 0 0x0 4 5 (65389824460505) box10627_12_gram5 box10627_12_gram6
private theorem box10627_12_gram4_checked : box10627_12_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10627_12_gram4_run box10627_12_gram4_left_eq box10627_12_gram4_right_eq box10627_12_gram5_checked box10627_12_gram6_checked

private def box10627_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram3_right.bind (run row10627Orientation.signs 18 0x408686b580545062605260a885b686b55062a052864060a885b686b5a2b5ba8585b68640))).map Grid.toRows)
private def box10627_12_gram7_run0 : Option (Grid 12) := box10627_12_gram7_run0Rows.map Grid.ofRows
private theorem box10627_12_gram7_run0_eq : (box10627_12_gram3_right.bind (run row10627Orientation.signs 18 0x408686b580545062605260a885b686b55062a052864060a885b686b5a2b5ba8585b68640)) = box10627_12_gram7_run0 := by decide +kernel

private theorem box10627_12_gram7_run : box10627_12_gram3_right.bind (run row10627Orientation.signs 18 0x408686b580545062605260a885b686b55062a052864060a885b686b5a2b5ba8585b68640) = box10627_12_gram7_run0 :=
  box10627_12_gram7_run0_eq

def box10627_12_gram7 : Tree 12 := .close 18 0x408686b580545062605260a885b686b55062a052864060a885b686b5a2b5ba8585b68640
private theorem box10627_12_gram7_checked : box10627_12_gram7.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box10627_12_gram7_run (by decide +kernel)

def box10627_12_gram3 : Tree 12 := .split 8 0x40314310403143804310403143804310 4 6 (-73916127129659) box10627_12_gram4 box10627_12_gram7
private theorem box10627_12_gram3_checked : box10627_12_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box10627_12_gram3_run box10627_12_gram3_left_eq box10627_12_gram3_right_eq box10627_12_gram4_checked box10627_12_gram7_checked

private def box10627_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_12_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5))).map Grid.toRows)
private def box10627_12_gram8_run0 : Option (Grid 12) := box10627_12_gram8_run0Rows.map Grid.ofRows
private theorem box10627_12_gram8_run0_eq : (box10627_12_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5)) = box10627_12_gram8_run0 := by decide +kernel

private theorem box10627_12_gram8_run : box10627_12_gram2_right.bind (run row10627Orientation.signs 6 0x4320321040832140432042a5) = box10627_12_gram8_run0 :=
  box10627_12_gram8_run0_eq

def box10627_12_gram8 : Tree 12 := .close 6 0x4320321040832140432042a5
private theorem box10627_12_gram8_checked : box10627_12_gram8.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box10627_12_gram8_run (by decide +kernel)

def box10627_12_gram2 : Tree 12 := .split 27 0x403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804031 4 5 (102001286662301) box10627_12_gram3 box10627_12_gram8
private theorem box10627_12_gram2_checked : box10627_12_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10627_12_gram2_run box10627_12_gram2_left_eq box10627_12_gram2_right_eq box10627_12_gram3_checked box10627_12_gram8_checked

def box10627_12_gram0 : Tree 12 := .split 15 0x5062a0526052321085baa2b5ba855062605250626052a083506260522130 4 6 (-119053892000608) box10627_12_gram1 box10627_12_gram2
private theorem box10627_12_gram0_checked : box10627_12_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_12_start = true :=
  Tree.checkToFrom_split_eq box10627_12_gram0_run box10627_12_gram0_left_eq box10627_12_gram0_right_eq box10627_12_gram1_checked box10627_12_gram2_checked

def box10627_12 : CoherenceTree 12 := .box box10627_12_gram0

theorem box10627_12_checked : box10627_12.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10627_12_gram0)
    box10627_12_start_eq box10627_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

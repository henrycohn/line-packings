module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13257_6_start : Option (Grid 12) := box13257_6_startRows.map Grid.ofRows
private theorem box13257_6_start_eq : (some (angleStart row13257Pattern row13257Cuts (206373934487043, 206743370393976))) = box13257_6_start := by decide +kernel

private def box13257_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_start.bind (run row13257Orientation.signs 5 0x84a986a597b461a4b674))).map Grid.toRows)
private def box13257_6_gram0_run0 : Option (Grid 12) := box13257_6_gram0_run0Rows.map Grid.ofRows
private theorem box13257_6_gram0_run0_eq : (box13257_6_start.bind (run row13257Orientation.signs 5 0x84a986a597b461a4b674)) = box13257_6_gram0_run0 := by decide +kernel

private theorem box13257_6_gram0_run : box13257_6_start.bind (run row13257Orientation.signs 5 0x84a986a597b461a4b674) = box13257_6_gram0_run0 :=
  box13257_6_gram0_run0_eq

private def box13257_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram0_run0 0 0 3 4 (113944985933378) false).map Grid.toRows)
private def box13257_6_gram0_left : Option (Grid 12) := box13257_6_gram0_leftRows.map Grid.ofRows
private theorem box13257_6_gram0_left_eq : splitChild? row13257Orientation.signs box13257_6_gram0_run0 0 0 3 4 (113944985933378) false = box13257_6_gram0_left := by decide +kernel

private def box13257_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram0_run0 0 0 3 4 (113944985933378) true).map Grid.toRows)
private def box13257_6_gram0_right : Option (Grid 12) := box13257_6_gram0_rightRows.map Grid.ofRows
private theorem box13257_6_gram0_right_eq : splitChild? row13257Orientation.signs box13257_6_gram0_run0 0 0 3 4 (113944985933378) true = box13257_6_gram0_right := by decide +kernel

private theorem box13257_6_gram1_run : box13257_6_gram0_left.bind (run row13257Orientation.signs 0 0x0) = box13257_6_gram0_left :=
  run_from_zero row13257Orientation.signs 0 box13257_6_gram0_left

private def box13257_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram0_left 0 0 3 9 (113944985933378) false).map Grid.toRows)
private def box13257_6_gram1_left : Option (Grid 12) := box13257_6_gram1_leftRows.map Grid.ofRows
private theorem box13257_6_gram1_left_eq : splitChild? row13257Orientation.signs box13257_6_gram0_left 0 0 3 9 (113944985933378) false = box13257_6_gram1_left := by decide +kernel

private def box13257_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram0_left 0 0 3 9 (113944985933378) true).map Grid.toRows)
private def box13257_6_gram1_right : Option (Grid 12) := box13257_6_gram1_rightRows.map Grid.ofRows
private theorem box13257_6_gram1_right_eq : splitChild? row13257Orientation.signs box13257_6_gram0_left 0 0 3 9 (113944985933378) true = box13257_6_gram1_right := by decide +kernel

private theorem box13257_6_gram2_run : box13257_6_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_6_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_6_gram1_left

private def box13257_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram1_left 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box13257_6_gram2_left : Option (Grid 12) := box13257_6_gram2_leftRows.map Grid.ofRows
private theorem box13257_6_gram2_left_eq : splitChild? row13257Orientation.signs box13257_6_gram1_left 0 0 3 4 (67545793703079) false = box13257_6_gram2_left := by decide +kernel

private def box13257_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram1_left 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box13257_6_gram2_right : Option (Grid 12) := box13257_6_gram2_rightRows.map Grid.ofRows
private theorem box13257_6_gram2_right_eq : splitChild? row13257Orientation.signs box13257_6_gram1_left 0 0 3 4 (67545793703079) true = box13257_6_gram2_right := by decide +kernel

private def box13257_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374))).map Grid.toRows)
private def box13257_6_gram3_run0 : Option (Grid 12) := box13257_6_gram3_run0Rows.map Grid.ofRows
private theorem box13257_6_gram3_run0_eq : (box13257_6_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374)) = box13257_6_gram3_run0 := by decide +kernel

private theorem box13257_6_gram3_run : box13257_6_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374) = box13257_6_gram3_run0 :=
  box13257_6_gram3_run0_eq

def box13257_6_gram3 : Tree 12 := .close 9 0x61b4b694b194917461749764617396436374
private theorem box13257_6_gram3_checked : box13257_6_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box13257_6_gram3_run (by decide +kernel)

private def box13257_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram2_right.bind (run row13257Orientation.signs 15 0x607460848674874084a9a89484a9a89484a9a89484909043903191434031))).map Grid.toRows)
private def box13257_6_gram4_run0 : Option (Grid 12) := box13257_6_gram4_run0Rows.map Grid.ofRows
private theorem box13257_6_gram4_run0_eq : (box13257_6_gram2_right.bind (run row13257Orientation.signs 15 0x607460848674874084a9a89484a9a89484a9a89484909043903191434031)) = box13257_6_gram4_run0 := by decide +kernel

private theorem box13257_6_gram4_run : box13257_6_gram2_right.bind (run row13257Orientation.signs 15 0x607460848674874084a9a89484a9a89484a9a89484909043903191434031) = box13257_6_gram4_run0 :=
  box13257_6_gram4_run0_eq

private def box13257_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram4_run0 0 0 3 9 (67545793703079) false).map Grid.toRows)
private def box13257_6_gram4_left : Option (Grid 12) := box13257_6_gram4_leftRows.map Grid.ofRows
private theorem box13257_6_gram4_left_eq : splitChild? row13257Orientation.signs box13257_6_gram4_run0 0 0 3 9 (67545793703079) false = box13257_6_gram4_left := by decide +kernel

private def box13257_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram4_run0 0 0 3 9 (67545793703079) true).map Grid.toRows)
private def box13257_6_gram4_right : Option (Grid 12) := box13257_6_gram4_rightRows.map Grid.ofRows
private theorem box13257_6_gram4_right_eq : splitChild? row13257Orientation.signs box13257_6_gram4_run0 0 0 3 9 (67545793703079) true = box13257_6_gram4_right := by decide +kernel

private def box13257_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram4_left.bind (run row13257Orientation.signs 12 0x40767084608486748764748380438740864084a9a8948493))).map Grid.toRows)
private def box13257_6_gram5_run0 : Option (Grid 12) := box13257_6_gram5_run0Rows.map Grid.ofRows
private theorem box13257_6_gram5_run0_eq : (box13257_6_gram4_left.bind (run row13257Orientation.signs 12 0x40767084608486748764748380438740864084a9a8948493)) = box13257_6_gram5_run0 := by decide +kernel

private theorem box13257_6_gram5_run : box13257_6_gram4_left.bind (run row13257Orientation.signs 12 0x40767084608486748764748380438740864084a9a8948493) = box13257_6_gram5_run0 :=
  box13257_6_gram5_run0_eq

def box13257_6_gram5 : Tree 12 := .close 12 0x40767084608486748764748380438740864084a9a8948493
private theorem box13257_6_gram5_checked : box13257_6_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box13257_6_gram5_run (by decide +kernel)

private def box13257_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram4_right.bind (run row13257Orientation.signs 13 0x80648673846086306374634063baa3b7b397a794b394a3949783))).map Grid.toRows)
private def box13257_6_gram6_run0 : Option (Grid 12) := box13257_6_gram6_run0Rows.map Grid.ofRows
private theorem box13257_6_gram6_run0_eq : (box13257_6_gram4_right.bind (run row13257Orientation.signs 13 0x80648673846086306374634063baa3b7b397a794b394a3949783)) = box13257_6_gram6_run0 := by decide +kernel

private theorem box13257_6_gram6_run : box13257_6_gram4_right.bind (run row13257Orientation.signs 13 0x80648673846086306374634063baa3b7b397a794b394a3949783) = box13257_6_gram6_run0 :=
  box13257_6_gram6_run0_eq

def box13257_6_gram6 : Tree 12 := .close 13 0x80648673846086306374634063baa3b7b397a794b394a3949783
private theorem box13257_6_gram6_checked : box13257_6_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box13257_6_gram6_run (by decide +kernel)

def box13257_6_gram4 : Tree 12 := .split 15 0x607460848674874084a9a89484a9a89484a9a89484909043903191434031 3 9 (67545793703079) box13257_6_gram5 box13257_6_gram6
private theorem box13257_6_gram4_checked : box13257_6_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_6_gram4_run box13257_6_gram4_left_eq box13257_6_gram4_right_eq box13257_6_gram5_checked box13257_6_gram6_checked

def box13257_6_gram2 : Tree 12 := .split 0 0x0 3 4 (67545793703079) box13257_6_gram3 box13257_6_gram4
private theorem box13257_6_gram2_checked : box13257_6_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_6_gram2_run box13257_6_gram2_left_eq box13257_6_gram2_right_eq box13257_6_gram3_checked box13257_6_gram4_checked

private theorem box13257_6_gram7_run : box13257_6_gram1_right.bind (run row13257Orientation.signs 0 0x0) = box13257_6_gram1_right :=
  run_from_zero row13257Orientation.signs 0 box13257_6_gram1_right

private def box13257_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram1_right 0 0 3 4 (67545793703079) false).map Grid.toRows)
private def box13257_6_gram7_left : Option (Grid 12) := box13257_6_gram7_leftRows.map Grid.ofRows
private theorem box13257_6_gram7_left_eq : splitChild? row13257Orientation.signs box13257_6_gram1_right 0 0 3 4 (67545793703079) false = box13257_6_gram7_left := by decide +kernel

private def box13257_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram1_right 0 0 3 4 (67545793703079) true).map Grid.toRows)
private def box13257_6_gram7_right : Option (Grid 12) := box13257_6_gram7_rightRows.map Grid.ofRows
private theorem box13257_6_gram7_right_eq : splitChild? row13257Orientation.signs box13257_6_gram1_right 0 0 3 4 (67545793703079) true = box13257_6_gram7_right := by decide +kernel

private def box13257_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_6_gram8_run0 : Option (Grid 12) := box13257_6_gram8_run0Rows.map Grid.ofRows
private theorem box13257_6_gram8_run0_eq : (box13257_6_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_6_gram8_run0 := by decide +kernel

private theorem box13257_6_gram8_run : box13257_6_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_6_gram8_run0 :=
  box13257_6_gram8_run0_eq

def box13257_6_gram8 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_6_gram8_checked : box13257_6_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box13257_6_gram8_run (by decide +kernel)

private def box13257_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram7_right.bind (run row13257Orientation.signs 3 0xa04190414031))).map Grid.toRows)
private def box13257_6_gram9_run0 : Option (Grid 12) := box13257_6_gram9_run0Rows.map Grid.ofRows
private theorem box13257_6_gram9_run0_eq : (box13257_6_gram7_right.bind (run row13257Orientation.signs 3 0xa04190414031)) = box13257_6_gram9_run0 := by decide +kernel

private theorem box13257_6_gram9_run : box13257_6_gram7_right.bind (run row13257Orientation.signs 3 0xa04190414031) = box13257_6_gram9_run0 :=
  box13257_6_gram9_run0_eq

private def box13257_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram9_run0 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box13257_6_gram9_left : Option (Grid 12) := box13257_6_gram9_leftRows.map Grid.ofRows
private theorem box13257_6_gram9_left_eq : splitChild? row13257Orientation.signs box13257_6_gram9_run0 0 0 3 9 (160344178163677) false = box13257_6_gram9_left := by decide +kernel

private def box13257_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_6_gram9_run0 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box13257_6_gram9_right : Option (Grid 12) := box13257_6_gram9_rightRows.map Grid.ofRows
private theorem box13257_6_gram9_right_eq : splitChild? row13257Orientation.signs box13257_6_gram9_run0 0 0 3 9 (160344178163677) true = box13257_6_gram9_right := by decide +kernel

private def box13257_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram9_left.bind (run row13257Orientation.signs 14 0x407370a6a076a794a094708460848674876497838740864084939043))).map Grid.toRows)
private def box13257_6_gram10_run0 : Option (Grid 12) := box13257_6_gram10_run0Rows.map Grid.ofRows
private theorem box13257_6_gram10_run0_eq : (box13257_6_gram9_left.bind (run row13257Orientation.signs 14 0x407370a6a076a794a094708460848674876497838740864084939043)) = box13257_6_gram10_run0 := by decide +kernel

private theorem box13257_6_gram10_run : box13257_6_gram9_left.bind (run row13257Orientation.signs 14 0x407370a6a076a794a094708460848674876497838740864084939043) = box13257_6_gram10_run0 :=
  box13257_6_gram10_run0_eq

def box13257_6_gram10 : Tree 12 := .close 14 0x407370a6a076a794a094708460848674876497838740864084939043
private theorem box13257_6_gram10_checked : box13257_6_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box13257_6_gram10_run (by decide +kernel)

private def box13257_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram9_right.bind (run row13257Orientation.signs 12 0x918381738743847191748764978387408640849381939143))).map Grid.toRows)
private def box13257_6_gram11_run0 : Option (Grid 12) := box13257_6_gram11_run0Rows.map Grid.ofRows
private theorem box13257_6_gram11_run0_eq : (box13257_6_gram9_right.bind (run row13257Orientation.signs 12 0x918381738743847191748764978387408640849381939143)) = box13257_6_gram11_run0 := by decide +kernel

private theorem box13257_6_gram11_run : box13257_6_gram9_right.bind (run row13257Orientation.signs 12 0x918381738743847191748764978387408640849381939143) = box13257_6_gram11_run0 :=
  box13257_6_gram11_run0_eq

def box13257_6_gram11 : Tree 12 := .close 12 0x918381738743847191748764978387408640849381939143
private theorem box13257_6_gram11_checked : box13257_6_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box13257_6_gram11_run (by decide +kernel)

def box13257_6_gram9 : Tree 12 := .split 3 0xa04190414031 3 9 (160344178163677) box13257_6_gram10 box13257_6_gram11
private theorem box13257_6_gram9_checked : box13257_6_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box13257_6_gram9_run box13257_6_gram9_left_eq box13257_6_gram9_right_eq box13257_6_gram10_checked box13257_6_gram11_checked

def box13257_6_gram7 : Tree 12 := .split 0 0x0 3 4 (67545793703079) box13257_6_gram8 box13257_6_gram9
private theorem box13257_6_gram7_checked : box13257_6_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13257_6_gram7_run box13257_6_gram7_left_eq box13257_6_gram7_right_eq box13257_6_gram8_checked box13257_6_gram9_checked

def box13257_6_gram1 : Tree 12 := .split 0 0x0 3 9 (113944985933378) box13257_6_gram2 box13257_6_gram7
private theorem box13257_6_gram1_checked : box13257_6_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_6_gram1_run box13257_6_gram1_left_eq box13257_6_gram1_right_eq box13257_6_gram2_checked box13257_6_gram7_checked

private def box13257_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_6_gram0_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_6_gram12_run0 : Option (Grid 12) := box13257_6_gram12_run0Rows.map Grid.ofRows
private theorem box13257_6_gram12_run0_eq : (box13257_6_gram0_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_6_gram12_run0 := by decide +kernel

private theorem box13257_6_gram12_run : box13257_6_gram0_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_6_gram12_run0 :=
  box13257_6_gram12_run0_eq

def box13257_6_gram12 : Tree 12 := .close 1 0x3041
private theorem box13257_6_gram12_checked : box13257_6_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box13257_6_gram12_run (by decide +kernel)

def box13257_6_gram0 : Tree 12 := .split 5 0x84a986a597b461a4b674 3 4 (113944985933378) box13257_6_gram1 box13257_6_gram12
private theorem box13257_6_gram0_checked : box13257_6_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_6_start = true :=
  Tree.checkToFrom_split_eq box13257_6_gram0_run box13257_6_gram0_left_eq box13257_6_gram0_right_eq box13257_6_gram1_checked box13257_6_gram12_checked

def box13257_6 : CoherenceTree 12 := .box box13257_6_gram0

theorem box13257_6_checked : box13257_6.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13257_6_gram0)
    box13257_6_start_eq box13257_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

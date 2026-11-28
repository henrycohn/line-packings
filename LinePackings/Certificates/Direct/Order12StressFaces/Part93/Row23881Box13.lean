module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23881_13_start : Option (Grid 12) := box23881_13_startRows.map Grid.ofRows
private theorem box23881_13_start_eq : (some (angleStart row23881Pattern row23881Cuts (208590549928640, 208959985835573))) = box23881_13_start := by decide +kernel

private def box23881_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_start.bind (run row23881Orientation.signs 9 0x213032102130321021303210213032102160))).map Grid.toRows)
private def box23881_13_gram0_run0 : Option (Grid 12) := box23881_13_gram0_run0Rows.map Grid.ofRows
private theorem box23881_13_gram0_run0_eq : (box23881_13_start.bind (run row23881Orientation.signs 9 0x213032102130321021303210213032102160)) = box23881_13_gram0_run0 := by decide +kernel

private theorem box23881_13_gram0_run : box23881_13_start.bind (run row23881Orientation.signs 9 0x213032102130321021303210213032102160) = box23881_13_gram0_run0 :=
  box23881_13_gram0_run0_eq

private def box23881_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram0_run0 0 0 1 11 (131946197402319) false).map Grid.toRows)
private def box23881_13_gram0_left : Option (Grid 12) := box23881_13_gram0_leftRows.map Grid.ofRows
private theorem box23881_13_gram0_left_eq : splitChild? row23881Orientation.signs box23881_13_gram0_run0 0 0 1 11 (131946197402319) false = box23881_13_gram0_left := by decide +kernel

private def box23881_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram0_run0 0 0 1 11 (131946197402319) true).map Grid.toRows)
private def box23881_13_gram0_right : Option (Grid 12) := box23881_13_gram0_rightRows.map Grid.ofRows
private theorem box23881_13_gram0_right_eq : splitChild? row23881Orientation.signs box23881_13_gram0_run0 0 0 1 11 (131946197402319) true = box23881_13_gram0_right := by decide +kernel

private def box23881_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram0_left.bind (run row23881Orientation.signs 21 0x53966352325121303210539621536352213032105396635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_13_gram1_run0 : Option (Grid 12) := box23881_13_gram1_run0Rows.map Grid.ofRows
private theorem box23881_13_gram1_run0_eq : (box23881_13_gram0_left.bind (run row23881Orientation.signs 21 0x53966352325121303210539621536352213032105396635221303210539663522130321021b521303210)) = box23881_13_gram1_run0 := by decide +kernel

private theorem box23881_13_gram1_run : box23881_13_gram0_left.bind (run row23881Orientation.signs 21 0x53966352325121303210539621536352213032105396635221303210539663522130321021b521303210) = box23881_13_gram1_run0 :=
  box23881_13_gram1_run0_eq

def box23881_13_gram1 : Tree 12 := .close 21 0x53966352325121303210539621536352213032105396635221303210539663522130321021b521303210
private theorem box23881_13_gram1_checked : box23881_13_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_13_gram1_run (by decide +kernel)

private def box23881_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram0_right.bind (run row23881Orientation.signs 1 0x5021))).map Grid.toRows)
private def box23881_13_gram2_run0 : Option (Grid 12) := box23881_13_gram2_run0Rows.map Grid.ofRows
private theorem box23881_13_gram2_run0_eq : (box23881_13_gram0_right.bind (run row23881Orientation.signs 1 0x5021)) = box23881_13_gram2_run0 := by decide +kernel

private theorem box23881_13_gram2_run : box23881_13_gram0_right.bind (run row23881Orientation.signs 1 0x5021) = box23881_13_gram2_run0 :=
  box23881_13_gram2_run0_eq

private def box23881_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram2_run0 0 0 0 5 (169941051897980) false).map Grid.toRows)
private def box23881_13_gram2_left : Option (Grid 12) := box23881_13_gram2_leftRows.map Grid.ofRows
private theorem box23881_13_gram2_left_eq : splitChild? row23881Orientation.signs box23881_13_gram2_run0 0 0 0 5 (169941051897980) false = box23881_13_gram2_left := by decide +kernel

private def box23881_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram2_run0 0 0 0 5 (169941051897980) true).map Grid.toRows)
private def box23881_13_gram2_right : Option (Grid 12) := box23881_13_gram2_rightRows.map Grid.ofRows
private theorem box23881_13_gram2_right_eq : splitChild? row23881Orientation.signs box23881_13_gram2_run0 0 0 0 5 (169941051897980) true = box23881_13_gram2_right := by decide +kernel

private def box23881_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram2_left.bind (run row23881Orientation.signs 23 0x32966395926592535321956021602130532063103210956261526052923150219160216021303210605250212150))).map Grid.toRows)
private def box23881_13_gram3_run0 : Option (Grid 12) := box23881_13_gram3_run0Rows.map Grid.ofRows
private theorem box23881_13_gram3_run0_eq : (box23881_13_gram2_left.bind (run row23881Orientation.signs 23 0x32966395926592535321956021602130532063103210956261526052923150219160216021303210605250212150)) = box23881_13_gram3_run0 := by decide +kernel

private theorem box23881_13_gram3_run : box23881_13_gram2_left.bind (run row23881Orientation.signs 23 0x32966395926592535321956021602130532063103210956261526052923150219160216021303210605250212150) = box23881_13_gram3_run0 :=
  box23881_13_gram3_run0_eq

def box23881_13_gram3 : Tree 12 := .close 23 0x32966395926592535321956021602130532063103210956261526052923150219160216021303210605250212150
private theorem box23881_13_gram3_checked : box23881_13_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_13_gram3_run (by decide +kernel)

private def box23881_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052))).map Grid.toRows)
private def box23881_13_gram4_run0 : Option (Grid 12) := box23881_13_gram4_run0Rows.map Grid.ofRows
private theorem box23881_13_gram4_run0_eq : (box23881_13_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052)) = box23881_13_gram4_run0 := by decide +kernel

private theorem box23881_13_gram4_run : box23881_13_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052) = box23881_13_gram4_run0 :=
  box23881_13_gram4_run0_eq

private def box23881_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram4_run0 0 0 1 11 (168585250234869) false).map Grid.toRows)
private def box23881_13_gram4_left : Option (Grid 12) := box23881_13_gram4_leftRows.map Grid.ofRows
private theorem box23881_13_gram4_left_eq : splitChild? row23881Orientation.signs box23881_13_gram4_run0 0 0 1 11 (168585250234869) false = box23881_13_gram4_left := by decide +kernel

private def box23881_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_13_gram4_run0 0 0 1 11 (168585250234869) true).map Grid.toRows)
private def box23881_13_gram4_right : Option (Grid 12) := box23881_13_gram4_rightRows.map Grid.ofRows
private theorem box23881_13_gram4_right_eq : splitChild? row23881Orientation.signs box23881_13_gram4_run0 0 0 1 11 (168585250234869) true = box23881_13_gram4_right := by decide +kernel

private def box23881_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram4_left.bind (run row23881Orientation.signs 22 0x5296925395605310321053969563215363526052503121303210539621606310605250315396631061b5b621))).map Grid.toRows)
private def box23881_13_gram5_run0 : Option (Grid 12) := box23881_13_gram5_run0Rows.map Grid.ofRows
private theorem box23881_13_gram5_run0_eq : (box23881_13_gram4_left.bind (run row23881Orientation.signs 22 0x5296925395605310321053969563215363526052503121303210539621606310605250315396631061b5b621)) = box23881_13_gram5_run0 := by decide +kernel

private theorem box23881_13_gram5_run : box23881_13_gram4_left.bind (run row23881Orientation.signs 22 0x5296925395605310321053969563215363526052503121303210539621606310605250315396631061b5b621) = box23881_13_gram5_run0 :=
  box23881_13_gram5_run0_eq

def box23881_13_gram5 : Tree 12 := .close 22 0x5296925395605310321053969563215363526052503121303210539621606310605250315396631061b5b621
private theorem box23881_13_gram5_checked : box23881_13_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_13_gram5_run (by decide +kernel)

private def box23881_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_13_gram4_right.bind (run row23881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23881_13_gram6_run0 : Option (Grid 12) := box23881_13_gram6_run0Rows.map Grid.ofRows
private theorem box23881_13_gram6_run0_eq : (box23881_13_gram4_right.bind (run row23881Orientation.signs 1 0xb031)) = box23881_13_gram6_run0 := by decide +kernel

private theorem box23881_13_gram6_run : box23881_13_gram4_right.bind (run row23881Orientation.signs 1 0xb031) = box23881_13_gram6_run0 :=
  box23881_13_gram6_run0_eq

def box23881_13_gram6 : Tree 12 := .close 1 0xb031
private theorem box23881_13_gram6_checked : box23881_13_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box23881_13_gram6_run (by decide +kernel)

def box23881_13_gram4 : Tree 12 := .split 4 0x2130321021606052 1 11 (168585250234869) box23881_13_gram5 box23881_13_gram6
private theorem box23881_13_gram4_checked : box23881_13_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_13_gram4_run box23881_13_gram4_left_eq box23881_13_gram4_right_eq box23881_13_gram5_checked box23881_13_gram6_checked

def box23881_13_gram2 : Tree 12 := .split 1 0x5021 0 5 (169941051897980) box23881_13_gram3 box23881_13_gram4
private theorem box23881_13_gram2_checked : box23881_13_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_13_gram2_run box23881_13_gram2_left_eq box23881_13_gram2_right_eq box23881_13_gram3_checked box23881_13_gram4_checked

def box23881_13_gram0 : Tree 12 := .split 9 0x213032102130321021303210213032102160 1 11 (131946197402319) box23881_13_gram1 box23881_13_gram2
private theorem box23881_13_gram0_checked : box23881_13_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_13_start = true :=
  Tree.checkToFrom_split_eq box23881_13_gram0_run box23881_13_gram0_left_eq box23881_13_gram0_right_eq box23881_13_gram1_checked box23881_13_gram2_checked

def box23881_13 : CoherenceTree 12 := .box box23881_13_gram0

theorem box23881_13_checked : box23881_13.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23881_13_gram0)
    box23881_13_start_eq box23881_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

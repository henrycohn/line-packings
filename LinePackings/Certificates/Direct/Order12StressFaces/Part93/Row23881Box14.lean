module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23881_14_start : Option (Grid 12) := box23881_14_startRows.map Grid.ofRows
private theorem box23881_14_start_eq : (some (angleStart row23881Pattern row23881Cuts (208959985835573, 209329421742506))) = box23881_14_start := by decide +kernel

private def box23881_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_start.bind (run row23881Orientation.signs 4 0x2130321021602130))).map Grid.toRows)
private def box23881_14_gram0_run0 : Option (Grid 12) := box23881_14_gram0_run0Rows.map Grid.ofRows
private theorem box23881_14_gram0_run0_eq : (box23881_14_start.bind (run row23881Orientation.signs 4 0x2130321021602130)) = box23881_14_gram0_run0 := by decide +kernel

private theorem box23881_14_gram0_run : box23881_14_start.bind (run row23881Orientation.signs 4 0x2130321021602130) = box23881_14_gram0_run0 :=
  box23881_14_gram0_run0_eq

private def box23881_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram0_run0 0 0 1 11 (131826618137063) false).map Grid.toRows)
private def box23881_14_gram0_left : Option (Grid 12) := box23881_14_gram0_leftRows.map Grid.ofRows
private theorem box23881_14_gram0_left_eq : splitChild? row23881Orientation.signs box23881_14_gram0_run0 0 0 1 11 (131826618137063) false = box23881_14_gram0_left := by decide +kernel

private def box23881_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram0_run0 0 0 1 11 (131826618137063) true).map Grid.toRows)
private def box23881_14_gram0_right : Option (Grid 12) := box23881_14_gram0_rightRows.map Grid.ofRows
private theorem box23881_14_gram0_right_eq : splitChild? row23881Orientation.signs box23881_14_gram0_run0 0 0 1 11 (131826618137063) true = box23881_14_gram0_right := by decide +kernel

private def box23881_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram0_left.bind (run row23881Orientation.signs 25 0x503150212130321053962153635232512130321053962153635232105396635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_14_gram1_run0 : Option (Grid 12) := box23881_14_gram1_run0Rows.map Grid.ofRows
private theorem box23881_14_gram1_run0_eq : (box23881_14_gram0_left.bind (run row23881Orientation.signs 25 0x503150212130321053962153635232512130321053962153635232105396635221303210539663522130321021b521303210)) = box23881_14_gram1_run0 := by decide +kernel

private theorem box23881_14_gram1_run : box23881_14_gram0_left.bind (run row23881Orientation.signs 25 0x503150212130321053962153635232512130321053962153635232105396635221303210539663522130321021b521303210) = box23881_14_gram1_run0 :=
  box23881_14_gram1_run0_eq

def box23881_14_gram1 : Tree 12 := .close 25 0x503150212130321053962153635232512130321053962153635232105396635221303210539663522130321021b521303210
private theorem box23881_14_gram1_checked : box23881_14_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_14_gram1_run (by decide +kernel)

private def box23881_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram0_right.bind (run row23881Orientation.signs 7 0x5021213032102130321021303210))).map Grid.toRows)
private def box23881_14_gram2_run0 : Option (Grid 12) := box23881_14_gram2_run0Rows.map Grid.ofRows
private theorem box23881_14_gram2_run0_eq : (box23881_14_gram0_right.bind (run row23881Orientation.signs 7 0x5021213032102130321021303210)) = box23881_14_gram2_run0 := by decide +kernel

private theorem box23881_14_gram2_run : box23881_14_gram0_right.bind (run row23881Orientation.signs 7 0x5021213032102130321021303210) = box23881_14_gram2_run0 :=
  box23881_14_gram2_run0_eq

private def box23881_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram2_run0 0 0 0 5 (170471627722294) false).map Grid.toRows)
private def box23881_14_gram2_left : Option (Grid 12) := box23881_14_gram2_leftRows.map Grid.ofRows
private theorem box23881_14_gram2_left_eq : splitChild? row23881Orientation.signs box23881_14_gram2_run0 0 0 0 5 (170471627722294) false = box23881_14_gram2_left := by decide +kernel

private def box23881_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram2_run0 0 0 0 5 (170471627722294) true).map Grid.toRows)
private def box23881_14_gram2_right : Option (Grid 12) := box23881_14_gram2_rightRows.map Grid.ofRows
private theorem box23881_14_gram2_right_eq : splitChild? row23881Orientation.signs box23881_14_gram2_run0 0 0 0 5 (170471627722294) true = box23881_14_gram2_right := by decide +kernel

private def box23881_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram2_left.bind (run row23881Orientation.signs 24 0x329663959265925363523251532195602160213053203210956260529231502192609160216021303210605250212150))).map Grid.toRows)
private def box23881_14_gram3_run0 : Option (Grid 12) := box23881_14_gram3_run0Rows.map Grid.ofRows
private theorem box23881_14_gram3_run0_eq : (box23881_14_gram2_left.bind (run row23881Orientation.signs 24 0x329663959265925363523251532195602160213053203210956260529231502192609160216021303210605250212150)) = box23881_14_gram3_run0 := by decide +kernel

private theorem box23881_14_gram3_run : box23881_14_gram2_left.bind (run row23881Orientation.signs 24 0x329663959265925363523251532195602160213053203210956260529231502192609160216021303210605250212150) = box23881_14_gram3_run0 :=
  box23881_14_gram3_run0_eq

def box23881_14_gram3 : Tree 12 := .close 24 0x329663959265925363523251532195602160213053203210956260529231502192609160216021303210605250212150
private theorem box23881_14_gram3_checked : box23881_14_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_14_gram3_run (by decide +kernel)

private def box23881_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052))).map Grid.toRows)
private def box23881_14_gram4_run0 : Option (Grid 12) := box23881_14_gram4_run0Rows.map Grid.ofRows
private theorem box23881_14_gram4_run0_eq : (box23881_14_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052)) = box23881_14_gram4_run0 := by decide +kernel

private theorem box23881_14_gram4_run : box23881_14_gram2_right.bind (run row23881Orientation.signs 4 0x2130321021606052) = box23881_14_gram4_run0 :=
  box23881_14_gram4_run0_eq

private def box23881_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram4_run0 0 0 1 11 (168133862570929) false).map Grid.toRows)
private def box23881_14_gram4_left : Option (Grid 12) := box23881_14_gram4_leftRows.map Grid.ofRows
private theorem box23881_14_gram4_left_eq : splitChild? row23881Orientation.signs box23881_14_gram4_run0 0 0 1 11 (168133862570929) false = box23881_14_gram4_left := by decide +kernel

private def box23881_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_14_gram4_run0 0 0 1 11 (168133862570929) true).map Grid.toRows)
private def box23881_14_gram4_right : Option (Grid 12) := box23881_14_gram4_rightRows.map Grid.ofRows
private theorem box23881_14_gram4_right_eq : splitChild? row23881Orientation.signs box23881_14_gram4_run0 0 0 1 11 (168133862570929) true = box23881_14_gram4_right := by decide +kernel

private def box23881_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram4_left.bind (run row23881Orientation.signs 19 0x5031539663523210539621536352213032105396216063105310605250315396631061b5b621))).map Grid.toRows)
private def box23881_14_gram5_run0 : Option (Grid 12) := box23881_14_gram5_run0Rows.map Grid.ofRows
private theorem box23881_14_gram5_run0_eq : (box23881_14_gram4_left.bind (run row23881Orientation.signs 19 0x5031539663523210539621536352213032105396216063105310605250315396631061b5b621)) = box23881_14_gram5_run0 := by decide +kernel

private theorem box23881_14_gram5_run : box23881_14_gram4_left.bind (run row23881Orientation.signs 19 0x5031539663523210539621536352213032105396216063105310605250315396631061b5b621) = box23881_14_gram5_run0 :=
  box23881_14_gram5_run0_eq

def box23881_14_gram5 : Tree 12 := .close 19 0x5031539663523210539621536352213032105396216063105310605250315396631061b5b621
private theorem box23881_14_gram5_checked : box23881_14_gram5.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box23881_14_gram5_run (by decide +kernel)

private def box23881_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_14_gram4_right.bind (run row23881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23881_14_gram6_run0 : Option (Grid 12) := box23881_14_gram6_run0Rows.map Grid.ofRows
private theorem box23881_14_gram6_run0_eq : (box23881_14_gram4_right.bind (run row23881Orientation.signs 1 0xb031)) = box23881_14_gram6_run0 := by decide +kernel

private theorem box23881_14_gram6_run : box23881_14_gram4_right.bind (run row23881Orientation.signs 1 0xb031) = box23881_14_gram6_run0 :=
  box23881_14_gram6_run0_eq

def box23881_14_gram6 : Tree 12 := .close 1 0xb031
private theorem box23881_14_gram6_checked : box23881_14_gram6.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box23881_14_gram6_run (by decide +kernel)

def box23881_14_gram4 : Tree 12 := .split 4 0x2130321021606052 1 11 (168133862570929) box23881_14_gram5 box23881_14_gram6
private theorem box23881_14_gram4_checked : box23881_14_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box23881_14_gram4_run box23881_14_gram4_left_eq box23881_14_gram4_right_eq box23881_14_gram5_checked box23881_14_gram6_checked

def box23881_14_gram2 : Tree 12 := .split 7 0x5021213032102130321021303210 0 5 (170471627722294) box23881_14_gram3 box23881_14_gram4
private theorem box23881_14_gram2_checked : box23881_14_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_14_gram2_run box23881_14_gram2_left_eq box23881_14_gram2_right_eq box23881_14_gram3_checked box23881_14_gram4_checked

def box23881_14_gram0 : Tree 12 := .split 4 0x2130321021602130 1 11 (131826618137063) box23881_14_gram1 box23881_14_gram2
private theorem box23881_14_gram0_checked : box23881_14_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_14_start = true :=
  Tree.checkToFrom_split_eq box23881_14_gram0_run box23881_14_gram0_left_eq box23881_14_gram0_right_eq box23881_14_gram1_checked box23881_14_gram2_checked

def box23881_14 : CoherenceTree 12 := .box box23881_14_gram0

theorem box23881_14_checked : box23881_14.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23881_14_gram0)
    box23881_14_start_eq box23881_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

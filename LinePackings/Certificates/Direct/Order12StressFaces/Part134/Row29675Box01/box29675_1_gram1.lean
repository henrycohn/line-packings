module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box01.Bounds

/-! # Gram checks for row 29675 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram0_left.bind (run row29675Orientation.signs 8 0xba40b094b451a174b1857184b8918721))).map Grid.toRows)
private def box29675_1_gram1_run0 : Option (Grid 12) := box29675_1_gram1_run0Rows.map Grid.ofRows
private theorem box29675_1_gram1_run0_eq : (box29675_1_gram0_left.bind (run row29675Orientation.signs 8 0xba40b094b451a174b1857184b8918721)) = box29675_1_gram1_run0 := by decide +kernel

private theorem box29675_1_gram1_run : box29675_1_gram0_left.bind (run row29675Orientation.signs 8 0xba40b094b451a174b1857184b8918721) = box29675_1_gram1_run0 :=
  box29675_1_gram1_run0_eq

private def box29675_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram1_run0 0 0 0 8 (84515233052346) false).map Grid.toRows)
private def box29675_1_gram1_left : Option (Grid 12) := box29675_1_gram1_leftRows.map Grid.ofRows
private theorem box29675_1_gram1_left_eq : splitChild? row29675Orientation.signs box29675_1_gram1_run0 0 0 0 8 (84515233052346) false = box29675_1_gram1_left := by decide +kernel

private def box29675_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram1_run0 0 0 0 8 (84515233052346) true).map Grid.toRows)
private def box29675_1_gram1_right : Option (Grid 12) := box29675_1_gram1_rightRows.map Grid.ofRows
private theorem box29675_1_gram1_right_eq : splitChild? row29675Orientation.signs box29675_1_gram1_run0 0 0 0 8 (84515233052346) true = box29675_1_gram1_right := by decide +kernel

private def box29675_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram1_left.bind (run row29675Orientation.signs 18 0xb2a1b281b871a27171a0a170217081302187b7a6b1857184708281728072768087408720))).map Grid.toRows)
private def box29675_1_gram2_run0 : Option (Grid 12) := box29675_1_gram2_run0Rows.map Grid.ofRows
private theorem box29675_1_gram2_run0_eq : (box29675_1_gram1_left.bind (run row29675Orientation.signs 18 0xb2a1b281b871a27171a0a170217081302187b7a6b1857184708281728072768087408720)) = box29675_1_gram2_run0 := by decide +kernel

private theorem box29675_1_gram2_run : box29675_1_gram1_left.bind (run row29675Orientation.signs 18 0xb2a1b281b871a27171a0a170217081302187b7a6b1857184708281728072768087408720) = box29675_1_gram2_run0 :=
  box29675_1_gram2_run0_eq

def box29675_1_gram2 : Tree 12 := .close 18 0xb2a1b281b871a27171a0a170217081302187b7a6b1857184708281728072768087408720
private theorem box29675_1_gram2_checked : box29675_1_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram2_run (by decide +kernel)

private def box29675_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram1_right.bind (run row29675Orientation.signs 7 0xb081b451b1857584548154808130))).map Grid.toRows)
private def box29675_1_gram3_run0 : Option (Grid 12) := box29675_1_gram3_run0Rows.map Grid.ofRows
private theorem box29675_1_gram3_run0_eq : (box29675_1_gram1_right.bind (run row29675Orientation.signs 7 0xb081b451b1857584548154808130)) = box29675_1_gram3_run0 := by decide +kernel

private theorem box29675_1_gram3_run : box29675_1_gram1_right.bind (run row29675Orientation.signs 7 0xb081b451b1857584548154808130) = box29675_1_gram3_run0 :=
  box29675_1_gram3_run0_eq

private def box29675_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram3_run0 0 0 0 8 (115330525644275) false).map Grid.toRows)
private def box29675_1_gram3_left : Option (Grid 12) := box29675_1_gram3_leftRows.map Grid.ofRows
private theorem box29675_1_gram3_left_eq : splitChild? row29675Orientation.signs box29675_1_gram3_run0 0 0 0 8 (115330525644275) false = box29675_1_gram3_left := by decide +kernel

private def box29675_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_1_gram3_run0 0 0 0 8 (115330525644275) true).map Grid.toRows)
private def box29675_1_gram3_right : Option (Grid 12) := box29675_1_gram3_rightRows.map Grid.ofRows
private theorem box29675_1_gram3_right_eq : splitChild? row29675Orientation.signs box29675_1_gram3_run0 0 0 0 8 (115330525644275) true = box29675_1_gram3_right := by decide +kernel

private def box29675_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram3_left.bind (run row29675Orientation.signs 17 0xb075b0a4b052b781b081b871b45150417540b7a654815081b8517680ba4087408130))).map Grid.toRows)
private def box29675_1_gram4_run0 : Option (Grid 12) := box29675_1_gram4_run0Rows.map Grid.ofRows
private theorem box29675_1_gram4_run0_eq : (box29675_1_gram3_left.bind (run row29675Orientation.signs 17 0xb075b0a4b052b781b081b871b45150417540b7a654815081b8517680ba4087408130)) = box29675_1_gram4_run0 := by decide +kernel

private theorem box29675_1_gram4_run : box29675_1_gram3_left.bind (run row29675Orientation.signs 17 0xb075b0a4b052b781b081b871b45150417540b7a654815081b8517680ba4087408130) = box29675_1_gram4_run0 :=
  box29675_1_gram4_run0_eq

def box29675_1_gram4 : Tree 12 := .close 17 0xb075b0a4b052b781b081b871b45150417540b7a654815081b8517680ba4087408130
private theorem box29675_1_gram4_checked : box29675_1_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box29675_1_gram4_run (by decide +kernel)

private def box29675_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_1_gram3_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_1_gram5_run0 : Option (Grid 12) := box29675_1_gram5_run0Rows.map Grid.ofRows
private theorem box29675_1_gram5_run0_eq : (box29675_1_gram3_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_1_gram5_run0 := by decide +kernel

private theorem box29675_1_gram5_run : box29675_1_gram3_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_1_gram5_run0 :=
  box29675_1_gram5_run0_eq

def box29675_1_gram5 : Tree 12 := .close 1 0x8210
private theorem box29675_1_gram5_checked : box29675_1_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_1_gram5_run (by decide +kernel)

def box29675_1_gram3 : Tree 12 := .split 7 0xb081b451b1857584548154808130 0 8 (115330525644275) box29675_1_gram4 box29675_1_gram5
private theorem box29675_1_gram3_checked : box29675_1_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box29675_1_gram3_run box29675_1_gram3_left_eq box29675_1_gram3_right_eq box29675_1_gram4_checked box29675_1_gram5_checked

def box29675_1_gram1 : Tree 12 := .split 8 0xba40b094b451a174b1857184b8918721 0 8 (84515233052346) box29675_1_gram2 box29675_1_gram3
theorem box29675_1_gram1_checked : box29675_1_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_1_gram1_run box29675_1_gram1_left_eq box29675_1_gram1_right_eq box29675_1_gram2_checked box29675_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

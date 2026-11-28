module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box11.Bounds

/-! # Gram checks for row 27641 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram0_left.bind (run row27641Orientation.signs 2 0x75a9a9b5))).map Grid.toRows)
private def box27641_11_gram1_run0 : Option (Grid 12) := box27641_11_gram1_run0Rows.map Grid.ofRows
private theorem box27641_11_gram1_run0_eq : (box27641_11_gram0_left.bind (run row27641Orientation.signs 2 0x75a9a9b5)) = box27641_11_gram1_run0 := by decide +kernel

private theorem box27641_11_gram1_run : box27641_11_gram0_left.bind (run row27641Orientation.signs 2 0x75a9a9b5) = box27641_11_gram1_run0 :=
  box27641_11_gram1_run0_eq

private def box27641_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram1_run0 0 0 1 9 (96202831323264) false).map Grid.toRows)
private def box27641_11_gram1_left : Option (Grid 12) := box27641_11_gram1_leftRows.map Grid.ofRows
private theorem box27641_11_gram1_left_eq : splitChild? row27641Orientation.signs box27641_11_gram1_run0 0 0 1 9 (96202831323264) false = box27641_11_gram1_left := by decide +kernel

private def box27641_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram1_run0 0 0 1 9 (96202831323264) true).map Grid.toRows)
private def box27641_11_gram1_right : Option (Grid 12) := box27641_11_gram1_rightRows.map Grid.ofRows
private theorem box27641_11_gram1_right_eq : splitChild? row27641Orientation.signs box27641_11_gram1_run0 0 0 1 9 (96202831323264) true = box27641_11_gram1_right := by decide +kernel

private def box27641_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram1_left.bind (run row27641Orientation.signs 9 0x9641b8a98193a841a1959184849381934391))).map Grid.toRows)
private def box27641_11_gram2_run0 : Option (Grid 12) := box27641_11_gram2_run0Rows.map Grid.ofRows
private theorem box27641_11_gram2_run0_eq : (box27641_11_gram1_left.bind (run row27641Orientation.signs 9 0x9641b8a98193a841a1959184849381934391)) = box27641_11_gram2_run0 := by decide +kernel

private theorem box27641_11_gram2_run : box27641_11_gram1_left.bind (run row27641Orientation.signs 9 0x9641b8a98193a841a1959184849381934391) = box27641_11_gram2_run0 :=
  box27641_11_gram2_run0_eq

private def box27641_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram2_run0 0 0 5 9 (-128070113111159) false).map Grid.toRows)
private def box27641_11_gram2_left : Option (Grid 12) := box27641_11_gram2_leftRows.map Grid.ofRows
private theorem box27641_11_gram2_left_eq : splitChild? row27641Orientation.signs box27641_11_gram2_run0 0 0 5 9 (-128070113111159) false = box27641_11_gram2_left := by decide +kernel

private def box27641_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram2_run0 0 0 5 9 (-128070113111159) true).map Grid.toRows)
private def box27641_11_gram2_right : Option (Grid 12) := box27641_11_gram2_rightRows.map Grid.ofRows
private theorem box27641_11_gram2_right_eq : splitChild? row27641Orientation.signs box27641_11_gram2_run0 0 0 5 9 (-128070113111159) true = box27641_11_gram2_right := by decide +kernel

private def box27641_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_11_gram3_run0 : Option (Grid 12) := box27641_11_gram3_run0Rows.map Grid.ofRows
private theorem box27641_11_gram3_run0_eq : (box27641_11_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_11_gram3_run0 := by decide +kernel

private theorem box27641_11_gram3_run : box27641_11_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_11_gram3_run0 :=
  box27641_11_gram3_run0_eq

def box27641_11_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_11_gram3_checked : box27641_11_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram3_run (by decide +kernel)

private def box27641_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram2_right.bind (run row27641Orientation.signs 11 0x97a87398a89797a8a89797a8a89797a8a84186b9a195))).map Grid.toRows)
private def box27641_11_gram4_run0 : Option (Grid 12) := box27641_11_gram4_run0Rows.map Grid.ofRows
private theorem box27641_11_gram4_run0_eq : (box27641_11_gram2_right.bind (run row27641Orientation.signs 11 0x97a87398a89797a8a89797a8a89797a8a84186b9a195)) = box27641_11_gram4_run0 := by decide +kernel

private theorem box27641_11_gram4_run : box27641_11_gram2_right.bind (run row27641Orientation.signs 11 0x97a87398a89797a8a89797a8a89797a8a84186b9a195) = box27641_11_gram4_run0 :=
  box27641_11_gram4_run0_eq

private def box27641_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram4_run0 0 0 1 9 (75420462784353) false).map Grid.toRows)
private def box27641_11_gram4_left : Option (Grid 12) := box27641_11_gram4_leftRows.map Grid.ofRows
private theorem box27641_11_gram4_left_eq : splitChild? row27641Orientation.signs box27641_11_gram4_run0 0 0 1 9 (75420462784353) false = box27641_11_gram4_left := by decide +kernel

private def box27641_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_11_gram4_run0 0 0 1 9 (75420462784353) true).map Grid.toRows)
private def box27641_11_gram4_right : Option (Grid 12) := box27641_11_gram4_rightRows.map Grid.ofRows
private theorem box27641_11_gram4_right_eq : splitChild? row27641Orientation.signs box27641_11_gram4_run0 0 0 1 9 (75420462784353) true = box27641_11_gram4_right := by decide +kernel

private def box27641_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram4_left.bind (run row27641Orientation.signs 21 0x9064607276819641864140317190612071a970a971a58694819460949184849386914391a09196419041))).map Grid.toRows)
private def box27641_11_gram5_run0 : Option (Grid 12) := box27641_11_gram5_run0Rows.map Grid.ofRows
private theorem box27641_11_gram5_run0_eq : (box27641_11_gram4_left.bind (run row27641Orientation.signs 21 0x9064607276819641864140317190612071a970a971a58694819460949184849386914391a09196419041)) = box27641_11_gram5_run0 := by decide +kernel

private theorem box27641_11_gram5_run : box27641_11_gram4_left.bind (run row27641Orientation.signs 21 0x9064607276819641864140317190612071a970a971a58694819460949184849386914391a09196419041) = box27641_11_gram5_run0 :=
  box27641_11_gram5_run0_eq

def box27641_11_gram5 : Tree 12 := .close 21 0x9064607276819641864140317190612071a970a971a58694819460949184849386914391a09196419041
private theorem box27641_11_gram5_checked : box27641_11_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_11_gram5_run (by decide +kernel)

private def box27641_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram4_right.bind (run row27641Orientation.signs 24 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a0918091a841403171a5a195819396419031))).map Grid.toRows)
private def box27641_11_gram6_run0 : Option (Grid 12) := box27641_11_gram6_run0Rows.map Grid.ofRows
private theorem box27641_11_gram6_run0_eq : (box27641_11_gram4_right.bind (run row27641Orientation.signs 24 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a0918091a841403171a5a195819396419031)) = box27641_11_gram6_run0 := by decide +kernel

private theorem box27641_11_gram6_run : box27641_11_gram4_right.bind (run row27641Orientation.signs 24 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a0918091a841403171a5a195819396419031) = box27641_11_gram6_run0 :=
  box27641_11_gram6_run0_eq

def box27641_11_gram6 : Tree 12 := .close 24 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a0918091a841403171a5a195819396419031
private theorem box27641_11_gram6_checked : box27641_11_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram6_run (by decide +kernel)

def box27641_11_gram4 : Tree 12 := .split 11 0x97a87398a89797a8a89797a8a89797a8a84186b9a195 1 9 (75420462784353) box27641_11_gram5 box27641_11_gram6
private theorem box27641_11_gram4_checked : box27641_11_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_11_gram4_run box27641_11_gram4_left_eq box27641_11_gram4_right_eq box27641_11_gram5_checked box27641_11_gram6_checked

def box27641_11_gram2 : Tree 12 := .split 9 0x9641b8a98193a841a1959184849381934391 5 9 (-128070113111159) box27641_11_gram3 box27641_11_gram4
private theorem box27641_11_gram2_checked : box27641_11_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram2_run box27641_11_gram2_left_eq box27641_11_gram2_right_eq box27641_11_gram3_checked box27641_11_gram4_checked

private def box27641_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_11_gram1_right.bind (run row27641Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27641_11_gram7_run0 : Option (Grid 12) := box27641_11_gram7_run0Rows.map Grid.ofRows
private theorem box27641_11_gram7_run0_eq : (box27641_11_gram1_right.bind (run row27641Orientation.signs 1 0xa195)) = box27641_11_gram7_run0 := by decide +kernel

private theorem box27641_11_gram7_run : box27641_11_gram1_right.bind (run row27641Orientation.signs 1 0xa195) = box27641_11_gram7_run0 :=
  box27641_11_gram7_run0_eq

def box27641_11_gram7 : Tree 12 := .close 1 0xa195
private theorem box27641_11_gram7_checked : box27641_11_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_11_gram7_run (by decide +kernel)

def box27641_11_gram1 : Tree 12 := .split 2 0x75a9a9b5 1 9 (96202831323264) box27641_11_gram2 box27641_11_gram7
theorem box27641_11_gram1_checked : box27641_11_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_11_gram1_run box27641_11_gram1_left_eq box27641_11_gram1_right_eq box27641_11_gram2_checked box27641_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box10.Bounds

/-! # Gram checks for row 27641 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram0_left.bind (run row27641Orientation.signs 12 0x95ba97a871a5ba53a34175a9a9b5ba95a3954395a1959153))).map Grid.toRows)
private def box27641_10_gram1_run0 : Option (Grid 12) := box27641_10_gram1_run0Rows.map Grid.ofRows
private theorem box27641_10_gram1_run0_eq : (box27641_10_gram0_left.bind (run row27641Orientation.signs 12 0x95ba97a871a5ba53a34175a9a9b5ba95a3954395a1959153)) = box27641_10_gram1_run0 := by decide +kernel

private theorem box27641_10_gram1_run : box27641_10_gram0_left.bind (run row27641Orientation.signs 12 0x95ba97a871a5ba53a34175a9a9b5ba95a3954395a1959153) = box27641_10_gram1_run0 :=
  box27641_10_gram1_run0_eq

private def box27641_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram1_run0 0 0 1 9 (96477100759706) false).map Grid.toRows)
private def box27641_10_gram1_left : Option (Grid 12) := box27641_10_gram1_leftRows.map Grid.ofRows
private theorem box27641_10_gram1_left_eq : splitChild? row27641Orientation.signs box27641_10_gram1_run0 0 0 1 9 (96477100759706) false = box27641_10_gram1_left := by decide +kernel

private def box27641_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram1_run0 0 0 1 9 (96477100759706) true).map Grid.toRows)
private def box27641_10_gram1_right : Option (Grid 12) := box27641_10_gram1_rightRows.map Grid.ofRows
private theorem box27641_10_gram1_right_eq : splitChild? row27641Orientation.signs box27641_10_gram1_run0 0 0 1 9 (96477100759706) true = box27641_10_gram1_right := by decide +kernel

private def box27641_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram1_left.bind (run row27641Orientation.signs 3 0xa84181939641))).map Grid.toRows)
private def box27641_10_gram2_run0 : Option (Grid 12) := box27641_10_gram2_run0Rows.map Grid.ofRows
private theorem box27641_10_gram2_run0_eq : (box27641_10_gram1_left.bind (run row27641Orientation.signs 3 0xa84181939641)) = box27641_10_gram2_run0 := by decide +kernel

private theorem box27641_10_gram2_run : box27641_10_gram1_left.bind (run row27641Orientation.signs 3 0xa84181939641) = box27641_10_gram2_run0 :=
  box27641_10_gram2_run0_eq

private def box27641_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram2_run0 0 0 5 9 (-127936876102459) false).map Grid.toRows)
private def box27641_10_gram2_left : Option (Grid 12) := box27641_10_gram2_leftRows.map Grid.ofRows
private theorem box27641_10_gram2_left_eq : splitChild? row27641Orientation.signs box27641_10_gram2_run0 0 0 5 9 (-127936876102459) false = box27641_10_gram2_left := by decide +kernel

private def box27641_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram2_run0 0 0 5 9 (-127936876102459) true).map Grid.toRows)
private def box27641_10_gram2_right : Option (Grid 12) := box27641_10_gram2_rightRows.map Grid.ofRows
private theorem box27641_10_gram2_right_eq : splitChild? row27641Orientation.signs box27641_10_gram2_run0 0 0 5 9 (-127936876102459) true = box27641_10_gram2_right := by decide +kernel

private def box27641_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5))).map Grid.toRows)
private def box27641_10_gram3_run0 : Option (Grid 12) := box27641_10_gram3_run0Rows.map Grid.ofRows
private theorem box27641_10_gram3_run0_eq : (box27641_10_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5)) = box27641_10_gram3_run0 := by decide +kernel

private theorem box27641_10_gram3_run : box27641_10_gram2_left.bind (run row27641Orientation.signs 1 0xa9b5) = box27641_10_gram3_run0 :=
  box27641_10_gram3_run0_eq

def box27641_10_gram3 : Tree 12 := .close 1 0xa9b5
private theorem box27641_10_gram3_checked : box27641_10_gram3.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram3_run (by decide +kernel)

private def box27641_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram2_right.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a84186b9b8a9a195))).map Grid.toRows)
private def box27641_10_gram4_run0 : Option (Grid 12) := box27641_10_gram4_run0Rows.map Grid.ofRows
private theorem box27641_10_gram4_run0_eq : (box27641_10_gram2_right.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a84186b9b8a9a195)) = box27641_10_gram4_run0 := by decide +kernel

private theorem box27641_10_gram4_run : box27641_10_gram2_right.bind (run row27641Orientation.signs 8 0x739897a8a89797a8a84186b9b8a9a195) = box27641_10_gram4_run0 :=
  box27641_10_gram4_run0_eq

private def box27641_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram4_run0 0 0 1 9 (74980345515710) false).map Grid.toRows)
private def box27641_10_gram4_left : Option (Grid 12) := box27641_10_gram4_leftRows.map Grid.ofRows
private theorem box27641_10_gram4_left_eq : splitChild? row27641Orientation.signs box27641_10_gram4_run0 0 0 1 9 (74980345515710) false = box27641_10_gram4_left := by decide +kernel

private def box27641_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_10_gram4_run0 0 0 1 9 (74980345515710) true).map Grid.toRows)
private def box27641_10_gram4_right : Option (Grid 12) := box27641_10_gram4_rightRows.map Grid.ofRows
private theorem box27641_10_gram4_right_eq : splitChild? row27641Orientation.signs box27641_10_gram4_run0 0 0 1 9 (74980345515710) true = box27641_10_gram4_right := by decide +kernel

private def box27641_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram4_left.bind (run row27641Orientation.signs 20 0x9064607276819641864140317190612071a970a98694819460949184849386914391a09196419041))).map Grid.toRows)
private def box27641_10_gram5_run0 : Option (Grid 12) := box27641_10_gram5_run0Rows.map Grid.ofRows
private theorem box27641_10_gram5_run0_eq : (box27641_10_gram4_left.bind (run row27641Orientation.signs 20 0x9064607276819641864140317190612071a970a98694819460949184849386914391a09196419041)) = box27641_10_gram5_run0 := by decide +kernel

private theorem box27641_10_gram5_run : box27641_10_gram4_left.bind (run row27641Orientation.signs 20 0x9064607276819641864140317190612071a970a98694819460949184849386914391a09196419041) = box27641_10_gram5_run0 :=
  box27641_10_gram5_run0_eq

def box27641_10_gram5 : Tree 12 := .close 20 0x9064607276819641864140317190612071a970a98694819460949184849386914391a09196419041
private theorem box27641_10_gram5_checked : box27641_10_gram5.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27641_10_gram5_run (by decide +kernel)

private def box27641_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram4_right.bind (run row27641Orientation.signs 25 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a09180919781a8418031403171a9a19581934391))).map Grid.toRows)
private def box27641_10_gram6_run0 : Option (Grid 12) := box27641_10_gram6_run0Rows.map Grid.ofRows
private theorem box27641_10_gram6_run0_eq : (box27641_10_gram4_right.bind (run row27641Orientation.signs 25 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a09180919781a8418031403171a9a19581934391)) = box27641_10_gram6_run0 := by decide +kernel

private theorem box27641_10_gram6_run : box27641_10_gram4_right.bind (run row27641Orientation.signs 25 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a09180919781a8418031403171a9a19581934391) = box27641_10_gram6_run0 :=
  box27641_10_gram6_run0_eq

def box27641_10_gram6 : Tree 12 := .close 25 0xa087a064607270627681864171a970a997a8a89760947193a69186918491a09180919781a8418031403171a9a19581934391
private theorem box27641_10_gram6_checked : box27641_10_gram6.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram6_run (by decide +kernel)

def box27641_10_gram4 : Tree 12 := .split 8 0x739897a8a89797a8a84186b9b8a9a195 1 9 (74980345515710) box27641_10_gram5 box27641_10_gram6
private theorem box27641_10_gram4_checked : box27641_10_gram4.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27641_10_gram4_run box27641_10_gram4_left_eq box27641_10_gram4_right_eq box27641_10_gram5_checked box27641_10_gram6_checked

def box27641_10_gram2 : Tree 12 := .split 3 0xa84181939641 5 9 (-127936876102459) box27641_10_gram3 box27641_10_gram4
private theorem box27641_10_gram2_checked : box27641_10_gram2.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram2_run box27641_10_gram2_left_eq box27641_10_gram2_right_eq box27641_10_gram3_checked box27641_10_gram4_checked

private def box27641_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_10_gram1_right.bind (run row27641Orientation.signs 25 0x706270919781768186b9b8a971a997a8a897ba956194609496549154819395a154a1a951a8419031403191a5a19581934391))).map Grid.toRows)
private def box27641_10_gram7_run0 : Option (Grid 12) := box27641_10_gram7_run0Rows.map Grid.ofRows
private theorem box27641_10_gram7_run0_eq : (box27641_10_gram1_right.bind (run row27641Orientation.signs 25 0x706270919781768186b9b8a971a997a8a897ba956194609496549154819395a154a1a951a8419031403191a5a19581934391)) = box27641_10_gram7_run0 := by decide +kernel

private theorem box27641_10_gram7_run : box27641_10_gram1_right.bind (run row27641Orientation.signs 25 0x706270919781768186b9b8a971a997a8a897ba956194609496549154819395a154a1a951a8419031403191a5a19581934391) = box27641_10_gram7_run0 :=
  box27641_10_gram7_run0_eq

def box27641_10_gram7 : Tree 12 := .close 25 0x706270919781768186b9b8a971a997a8a897ba956194609496549154819395a154a1a951a8419031403191a5a19581934391
private theorem box27641_10_gram7_checked : box27641_10_gram7.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27641_10_gram7_run (by decide +kernel)

def box27641_10_gram1 : Tree 12 := .split 12 0x95ba97a871a5ba53a34175a9a9b5ba95a3954395a1959153 1 9 (96477100759706) box27641_10_gram2 box27641_10_gram7
theorem box27641_10_gram1_checked : box27641_10_gram1.checkToFrom row27641Orientation.signs (fun _ => false) box27641_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27641_10_gram1_run box27641_10_gram1_left_eq box27641_10_gram1_right_eq box27641_10_gram2_checked box27641_10_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

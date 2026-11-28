module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box02.Bounds

/-! # Gram checks for row 29675 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram0_left.bind (run row29675Orientation.signs 8 0xa841a174731071848130b89180418721))).map Grid.toRows)
private def box29675_2_gram1_run0 : Option (Grid 12) := box29675_2_gram1_run0Rows.map Grid.ofRows
private theorem box29675_2_gram1_run0_eq : (box29675_2_gram0_left.bind (run row29675Orientation.signs 8 0xa841a174731071848130b89180418721)) = box29675_2_gram1_run0 := by decide +kernel

private theorem box29675_2_gram1_run : box29675_2_gram0_left.bind (run row29675Orientation.signs 8 0xa841a174731071848130b89180418721) = box29675_2_gram1_run0 :=
  box29675_2_gram1_run0_eq

private def box29675_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram1_run0 0 0 0 8 (84372071608004) false).map Grid.toRows)
private def box29675_2_gram1_left : Option (Grid 12) := box29675_2_gram1_leftRows.map Grid.ofRows
private theorem box29675_2_gram1_left_eq : splitChild? row29675Orientation.signs box29675_2_gram1_run0 0 0 0 8 (84372071608004) false = box29675_2_gram1_left := by decide +kernel

private def box29675_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram1_run0 0 0 0 8 (84372071608004) true).map Grid.toRows)
private def box29675_2_gram1_right : Option (Grid 12) := box29675_2_gram1_rightRows.map Grid.ofRows
private theorem box29675_2_gram1_right_eq : splitChild? row29675Orientation.signs box29675_2_gram1_run0 0 0 0 8 (84372071608004) true = box29675_2_gram1_right := by decide +kernel

private def box29675_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram1_left.bind (run row29675Orientation.signs 22 0xb2a1ba91a271b261a931ba21a280a870a170217061872187b185718461836182708283717680874081308720))).map Grid.toRows)
private def box29675_2_gram2_run0 : Option (Grid 12) := box29675_2_gram2_run0Rows.map Grid.ofRows
private theorem box29675_2_gram2_run0_eq : (box29675_2_gram1_left.bind (run row29675Orientation.signs 22 0xb2a1ba91a271b261a931ba21a280a870a170217061872187b185718461836182708283717680874081308720)) = box29675_2_gram2_run0 := by decide +kernel

private theorem box29675_2_gram2_run : box29675_2_gram1_left.bind (run row29675Orientation.signs 22 0xb2a1ba91a271b261a931ba21a280a870a170217061872187b185718461836182708283717680874081308720) = box29675_2_gram2_run0 :=
  box29675_2_gram2_run0_eq

def box29675_2_gram2 : Tree 12 := .close 22 0xb2a1ba91a271b261a931ba21a280a870a170217061872187b185718461836182708283717680874081308720
private theorem box29675_2_gram2_checked : box29675_2_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram2_run (by decide +kernel)

private def box29675_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram1_right.bind (run row29675Orientation.signs 6 0xb094b485b185548190818130))).map Grid.toRows)
private def box29675_2_gram3_run0 : Option (Grid 12) := box29675_2_gram3_run0Rows.map Grid.ofRows
private theorem box29675_2_gram3_run0_eq : (box29675_2_gram1_right.bind (run row29675Orientation.signs 6 0xb094b485b185548190818130)) = box29675_2_gram3_run0 := by decide +kernel

private theorem box29675_2_gram3_run : box29675_2_gram1_right.bind (run row29675Orientation.signs 6 0xb094b485b185548190818130) = box29675_2_gram3_run0 :=
  box29675_2_gram3_run0_eq

private def box29675_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram3_run0 0 0 0 8 (112333248141860) false).map Grid.toRows)
private def box29675_2_gram3_left : Option (Grid 12) := box29675_2_gram3_leftRows.map Grid.ofRows
private theorem box29675_2_gram3_left_eq : splitChild? row29675Orientation.signs box29675_2_gram3_run0 0 0 0 8 (112333248141860) false = box29675_2_gram3_left := by decide +kernel

private def box29675_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_2_gram3_run0 0 0 0 8 (112333248141860) true).map Grid.toRows)
private def box29675_2_gram3_right : Option (Grid 12) := box29675_2_gram3_rightRows.map Grid.ofRows
private theorem box29675_2_gram3_right_eq : splitChild? row29675Orientation.signs box29675_2_gram3_run0 0 0 0 8 (112333248141860) true = box29675_2_gram3_right := by decide +kernel

private def box29675_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram3_left.bind (run row29675Orientation.signs 16 0xb0a4b052b071b451b7a6b094b7815481b851b4515041b7a07680ba4087408130))).map Grid.toRows)
private def box29675_2_gram4_run0 : Option (Grid 12) := box29675_2_gram4_run0Rows.map Grid.ofRows
private theorem box29675_2_gram4_run0_eq : (box29675_2_gram3_left.bind (run row29675Orientation.signs 16 0xb0a4b052b071b451b7a6b094b7815481b851b4515041b7a07680ba4087408130)) = box29675_2_gram4_run0 := by decide +kernel

private theorem box29675_2_gram4_run : box29675_2_gram3_left.bind (run row29675Orientation.signs 16 0xb0a4b052b071b451b7a6b094b7815481b851b4515041b7a07680ba4087408130) = box29675_2_gram4_run0 :=
  box29675_2_gram4_run0_eq

def box29675_2_gram4 : Tree 12 := .close 16 0xb0a4b052b071b451b7a6b094b7815481b851b4515041b7a07680ba4087408130
private theorem box29675_2_gram4_checked : box29675_2_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box29675_2_gram4_run (by decide +kernel)

private def box29675_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_2_gram3_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_2_gram5_run0 : Option (Grid 12) := box29675_2_gram5_run0Rows.map Grid.ofRows
private theorem box29675_2_gram5_run0_eq : (box29675_2_gram3_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_2_gram5_run0 := by decide +kernel

private theorem box29675_2_gram5_run : box29675_2_gram3_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_2_gram5_run0 :=
  box29675_2_gram5_run0_eq

def box29675_2_gram5 : Tree 12 := .close 1 0x8210
private theorem box29675_2_gram5_checked : box29675_2_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_2_gram5_run (by decide +kernel)

def box29675_2_gram3 : Tree 12 := .split 6 0xb094b485b185548190818130 0 8 (112333248141860) box29675_2_gram4 box29675_2_gram5
private theorem box29675_2_gram3_checked : box29675_2_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box29675_2_gram3_run box29675_2_gram3_left_eq box29675_2_gram3_right_eq box29675_2_gram4_checked box29675_2_gram5_checked

def box29675_2_gram1 : Tree 12 := .split 8 0xa841a174731071848130b89180418721 0 8 (84372071608004) box29675_2_gram2 box29675_2_gram3
theorem box29675_2_gram1_checked : box29675_2_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_2_gram1_run box29675_2_gram1_left_eq box29675_2_gram1_right_eq box29675_2_gram2_checked box29675_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

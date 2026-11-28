module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

/-! # Gram checks for row 28422 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram0_left.bind (run row28422Orientation.signs 8 0x97817190978171909781713097207120))).map Grid.toRows)
private def box28422_13_gram1_run0 : Option (Grid 12) := box28422_13_gram1_run0Rows.map Grid.ofRows
private theorem box28422_13_gram1_run0_eq : (box28422_13_gram0_left.bind (run row28422Orientation.signs 8 0x97817190978171909781713097207120)) = box28422_13_gram1_run0 := by decide +kernel

private theorem box28422_13_gram1_run : box28422_13_gram0_left.bind (run row28422Orientation.signs 8 0x97817190978171909781713097207120) = box28422_13_gram1_run0 :=
  box28422_13_gram1_run0_eq

private def box28422_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram1_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box28422_13_gram1_left : Option (Grid 12) := box28422_13_gram1_leftRows.map Grid.ofRows
private theorem box28422_13_gram1_left_eq : splitChild? row28422Orientation.signs box28422_13_gram1_run0 0 0 4 7 (-118321138968951) false = box28422_13_gram1_left := by decide +kernel

private def box28422_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram1_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box28422_13_gram1_right : Option (Grid 12) := box28422_13_gram1_rightRows.map Grid.ofRows
private theorem box28422_13_gram1_right_eq : splitChild? row28422Orientation.signs box28422_13_gram1_run0 0 0 4 7 (-118321138968951) true = box28422_13_gram1_right := by decide +kernel

private def box28422_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram1_left.bind (run row28422Orientation.signs 7 0x908797a4a97097a4973171909740))).map Grid.toRows)
private def box28422_13_gram2_run0 : Option (Grid 12) := box28422_13_gram2_run0Rows.map Grid.ofRows
private theorem box28422_13_gram2_run0_eq : (box28422_13_gram1_left.bind (run row28422Orientation.signs 7 0x908797a4a97097a4973171909740)) = box28422_13_gram2_run0 := by decide +kernel

private theorem box28422_13_gram2_run : box28422_13_gram1_left.bind (run row28422Orientation.signs 7 0x908797a4a97097a4973171909740) = box28422_13_gram2_run0 :=
  box28422_13_gram2_run0_eq

def box28422_13_gram2 : Tree 12 := .close 7 0x908797a4a97097a4973171909740
private theorem box28422_13_gram2_checked : box28422_13_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram2_run (by decide +kernel)

private theorem box28422_13_gram3_run : box28422_13_gram1_right.bind (run row28422Orientation.signs 0 0x0) = box28422_13_gram1_right :=
  run_from_zero row28422Orientation.signs 0 box28422_13_gram1_right

private def box28422_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram1_right 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box28422_13_gram3_left : Option (Grid 12) := box28422_13_gram3_leftRows.map Grid.ofRows
private theorem box28422_13_gram3_left_eq : splitChild? row28422Orientation.signs box28422_13_gram1_right 0 0 4 7 (-73001715535640) false = box28422_13_gram3_left := by decide +kernel

private def box28422_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram1_right 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box28422_13_gram3_right : Option (Grid 12) := box28422_13_gram3_rightRows.map Grid.ofRows
private theorem box28422_13_gram3_right_eq : splitChild? row28422Orientation.signs box28422_13_gram1_right 0 0 4 7 (-73001715535640) true = box28422_13_gram3_right := by decide +kernel

private def box28422_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram3_left.bind (run row28422Orientation.signs 12 0x40a7a097a087a974a8937041719097a471a4a194a9749740))).map Grid.toRows)
private def box28422_13_gram4_run0 : Option (Grid 12) := box28422_13_gram4_run0Rows.map Grid.ofRows
private theorem box28422_13_gram4_run0_eq : (box28422_13_gram3_left.bind (run row28422Orientation.signs 12 0x40a7a097a087a974a8937041719097a471a4a194a9749740)) = box28422_13_gram4_run0 := by decide +kernel

private theorem box28422_13_gram4_run : box28422_13_gram3_left.bind (run row28422Orientation.signs 12 0x40a7a097a087a974a8937041719097a471a4a194a9749740) = box28422_13_gram4_run0 :=
  box28422_13_gram4_run0_eq

def box28422_13_gram4 : Tree 12 := .close 12 0x40a7a097a087a974a8937041719097a471a4a194a9749740
private theorem box28422_13_gram4_checked : box28422_13_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram4_run (by decide +kernel)

private def box28422_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram3_right.bind (run row28422Orientation.signs 18 0x847282914291927182717190219092709740972070847092423142903290219092709740))).map Grid.toRows)
private def box28422_13_gram5_run0 : Option (Grid 12) := box28422_13_gram5_run0Rows.map Grid.ofRows
private theorem box28422_13_gram5_run0_eq : (box28422_13_gram3_right.bind (run row28422Orientation.signs 18 0x847282914291927182717190219092709740972070847092423142903290219092709740)) = box28422_13_gram5_run0 := by decide +kernel

private theorem box28422_13_gram5_run : box28422_13_gram3_right.bind (run row28422Orientation.signs 18 0x847282914291927182717190219092709740972070847092423142903290219092709740) = box28422_13_gram5_run0 :=
  box28422_13_gram5_run0_eq

def box28422_13_gram5 : Tree 12 := .close 18 0x847282914291927182717190219092709740972070847092423142903290219092709740
private theorem box28422_13_gram5_checked : box28422_13_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram5_run (by decide +kernel)

def box28422_13_gram3 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box28422_13_gram4 box28422_13_gram5
private theorem box28422_13_gram3_checked : box28422_13_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram3_run box28422_13_gram3_left_eq box28422_13_gram3_right_eq box28422_13_gram4_checked box28422_13_gram5_checked

def box28422_13_gram1 : Tree 12 := .split 8 0x97817190978171909781713097207120 4 7 (-118321138968951) box28422_13_gram2 box28422_13_gram3
theorem box28422_13_gram1_checked : box28422_13_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram1_run box28422_13_gram1_left_eq box28422_13_gram1_right_eq box28422_13_gram2_checked box28422_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

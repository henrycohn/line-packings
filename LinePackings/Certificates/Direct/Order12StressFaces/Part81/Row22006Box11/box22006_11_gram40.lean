module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram2_right.bind (run row22006Orientation.signs 2 0xb6816581))).map Grid.toRows)
private def box22006_11_gram40_run0 : Option (Grid 12) := box22006_11_gram40_run0Rows.map Grid.ofRows
private theorem box22006_11_gram40_run0_eq : (box22006_11_gram2_right.bind (run row22006Orientation.signs 2 0xb6816581)) = box22006_11_gram40_run0 := by decide +kernel

private theorem box22006_11_gram40_run : box22006_11_gram2_right.bind (run row22006Orientation.signs 2 0xb6816581) = box22006_11_gram40_run0 :=
  box22006_11_gram40_run0_eq

private def box22006_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram40_run0 0 0 7 11 (-71452509214338) false).map Grid.toRows)
private def box22006_11_gram40_left : Option (Grid 12) := box22006_11_gram40_leftRows.map Grid.ofRows
private theorem box22006_11_gram40_left_eq : splitChild? row22006Orientation.signs box22006_11_gram40_run0 0 0 7 11 (-71452509214338) false = box22006_11_gram40_left := by decide +kernel

private def box22006_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram40_run0 0 0 7 11 (-71452509214338) true).map Grid.toRows)
private def box22006_11_gram40_right : Option (Grid 12) := box22006_11_gram40_rightRows.map Grid.ofRows
private theorem box22006_11_gram40_right_eq : splitChild? row22006Orientation.signs box22006_11_gram40_run0 0 0 7 11 (-71452509214338) true = box22006_11_gram40_right := by decide +kernel

private def box22006_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram40_left.bind (run row22006Orientation.signs 13 0x5062653250616031613063b9b3866184635265b784a784b674b6))).map Grid.toRows)
private def box22006_11_gram41_run0 : Option (Grid 12) := box22006_11_gram41_run0Rows.map Grid.ofRows
private theorem box22006_11_gram41_run0_eq : (box22006_11_gram40_left.bind (run row22006Orientation.signs 13 0x5062653250616031613063b9b3866184635265b784a784b674b6)) = box22006_11_gram41_run0 := by decide +kernel

private theorem box22006_11_gram41_run : box22006_11_gram40_left.bind (run row22006Orientation.signs 13 0x5062653250616031613063b9b3866184635265b784a784b674b6) = box22006_11_gram41_run0 :=
  box22006_11_gram41_run0_eq

def box22006_11_gram41 : Tree 12 := .close 13 0x5062653250616031613063b9b3866184635265b784a784b674b6
private theorem box22006_11_gram41_checked : box22006_11_gram41.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box22006_11_gram41_run (by decide +kernel)

private def box22006_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram40_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_11_gram42_run0 : Option (Grid 12) := box22006_11_gram42_run0Rows.map Grid.ofRows
private theorem box22006_11_gram42_run0_eq : (box22006_11_gram40_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7)) = box22006_11_gram42_run0 := by decide +kernel

private theorem box22006_11_gram42_run : box22006_11_gram40_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7) = box22006_11_gram42_run0 :=
  box22006_11_gram42_run0_eq

def box22006_11_gram42 : Tree 12 := .close 4 0xb7a8a8b7b7a8a8b7
private theorem box22006_11_gram42_checked : box22006_11_gram42.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram42_run (by decide +kernel)

def box22006_11_gram40 : Tree 12 := .split 2 0xb6816581 7 11 (-71452509214338) box22006_11_gram41 box22006_11_gram42
theorem box22006_11_gram40_checked : box22006_11_gram40.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box22006_11_gram40_run box22006_11_gram40_left_eq box22006_11_gram40_right_eq box22006_11_gram41_checked box22006_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

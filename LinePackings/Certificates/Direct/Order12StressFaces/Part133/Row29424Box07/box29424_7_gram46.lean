module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

/-! # Gram checks for row 29424 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram12_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_7_gram46_run0 : Option (Grid 12) := box29424_7_gram46_run0Rows.map Grid.ofRows
private theorem box29424_7_gram46_run0_eq : (box29424_7_gram12_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_7_gram46_run0 := by decide +kernel

private theorem box29424_7_gram46_run : box29424_7_gram12_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_7_gram46_run0 :=
  box29424_7_gram46_run0_eq

private def box29424_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram46_run0 0 0 0 8 (164001563209844) false).map Grid.toRows)
private def box29424_7_gram46_left : Option (Grid 12) := box29424_7_gram46_leftRows.map Grid.ofRows
private theorem box29424_7_gram46_left_eq : splitChild? row29424Orientation.signs box29424_7_gram46_run0 0 0 0 8 (164001563209844) false = box29424_7_gram46_left := by decide +kernel

private def box29424_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram46_run0 0 0 0 8 (164001563209844) true).map Grid.toRows)
private def box29424_7_gram46_right : Option (Grid 12) := box29424_7_gram46_rightRows.map Grid.ofRows
private theorem box29424_7_gram46_right_eq : splitChild? row29424Orientation.signs box29424_7_gram46_run0 0 0 0 8 (164001563209844) true = box29424_7_gram46_right := by decide +kernel

private def box29424_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram46_left.bind (run row29424Orientation.signs 6 0x217071407062603161746074))).map Grid.toRows)
private def box29424_7_gram47_run0 : Option (Grid 12) := box29424_7_gram47_run0Rows.map Grid.ofRows
private theorem box29424_7_gram47_run0_eq : (box29424_7_gram46_left.bind (run row29424Orientation.signs 6 0x217071407062603161746074)) = box29424_7_gram47_run0 := by decide +kernel

private theorem box29424_7_gram47_run : box29424_7_gram46_left.bind (run row29424Orientation.signs 6 0x217071407062603161746074) = box29424_7_gram47_run0 :=
  box29424_7_gram47_run0_eq

private def box29424_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram47_run0 0 0 2 4 (-61681340397250) false).map Grid.toRows)
private def box29424_7_gram47_left : Option (Grid 12) := box29424_7_gram47_leftRows.map Grid.ofRows
private theorem box29424_7_gram47_left_eq : splitChild? row29424Orientation.signs box29424_7_gram47_run0 0 0 2 4 (-61681340397250) false = box29424_7_gram47_left := by decide +kernel

private def box29424_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram47_run0 0 0 2 4 (-61681340397250) true).map Grid.toRows)
private def box29424_7_gram47_right : Option (Grid 12) := box29424_7_gram47_rightRows.map Grid.ofRows
private theorem box29424_7_gram47_right_eq : splitChild? row29424Orientation.signs box29424_7_gram47_run0 0 0 2 4 (-61681340397250) true = box29424_7_gram47_right := by decide +kernel

private def box29424_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram47_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042))).map Grid.toRows)
private def box29424_7_gram48_run0 : Option (Grid 12) := box29424_7_gram48_run0Rows.map Grid.ofRows
private theorem box29424_7_gram48_run0_eq : (box29424_7_gram47_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042)) = box29424_7_gram48_run0 := by decide +kernel

private theorem box29424_7_gram48_run : box29424_7_gram47_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042) = box29424_7_gram48_run0 :=
  box29424_7_gram48_run0_eq

def box29424_7_gram48 : Tree 12 := .close 8 0x31203240324121402170714070626042
private theorem box29424_7_gram48_checked : box29424_7_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram48_run (by decide +kernel)

private def box29424_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram47_right.bind (run row29424Orientation.signs 4 0x4321324021403210))).map Grid.toRows)
private def box29424_7_gram49_run0 : Option (Grid 12) := box29424_7_gram49_run0Rows.map Grid.ofRows
private theorem box29424_7_gram49_run0_eq : (box29424_7_gram47_right.bind (run row29424Orientation.signs 4 0x4321324021403210)) = box29424_7_gram49_run0 := by decide +kernel

private theorem box29424_7_gram49_run : box29424_7_gram47_right.bind (run row29424Orientation.signs 4 0x4321324021403210) = box29424_7_gram49_run0 :=
  box29424_7_gram49_run0_eq

def box29424_7_gram49 : Tree 12 := .close 4 0x4321324021403210
private theorem box29424_7_gram49_checked : box29424_7_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram49_run (by decide +kernel)

def box29424_7_gram47 : Tree 12 := .split 6 0x217071407062603161746074 2 4 (-61681340397250) box29424_7_gram48 box29424_7_gram49
private theorem box29424_7_gram47_checked : box29424_7_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram47_run box29424_7_gram47_left_eq box29424_7_gram47_right_eq box29424_7_gram48_checked box29424_7_gram49_checked

private def box29424_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram46_right.bind (run row29424Orientation.signs 6 0x217071407062603161746074))).map Grid.toRows)
private def box29424_7_gram50_run0 : Option (Grid 12) := box29424_7_gram50_run0Rows.map Grid.ofRows
private theorem box29424_7_gram50_run0_eq : (box29424_7_gram46_right.bind (run row29424Orientation.signs 6 0x217071407062603161746074)) = box29424_7_gram50_run0 := by decide +kernel

private theorem box29424_7_gram50_run : box29424_7_gram46_right.bind (run row29424Orientation.signs 6 0x217071407062603161746074) = box29424_7_gram50_run0 :=
  box29424_7_gram50_run0_eq

private def box29424_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram50_run0 0 0 2 4 (-61681340397250) false).map Grid.toRows)
private def box29424_7_gram50_left : Option (Grid 12) := box29424_7_gram50_leftRows.map Grid.ofRows
private theorem box29424_7_gram50_left_eq : splitChild? row29424Orientation.signs box29424_7_gram50_run0 0 0 2 4 (-61681340397250) false = box29424_7_gram50_left := by decide +kernel

private def box29424_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram50_run0 0 0 2 4 (-61681340397250) true).map Grid.toRows)
private def box29424_7_gram50_right : Option (Grid 12) := box29424_7_gram50_rightRows.map Grid.ofRows
private theorem box29424_7_gram50_right_eq : splitChild? row29424Orientation.signs box29424_7_gram50_run0 0 0 2 4 (-61681340397250) true = box29424_7_gram50_right := by decide +kernel

private def box29424_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram50_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042))).map Grid.toRows)
private def box29424_7_gram51_run0 : Option (Grid 12) := box29424_7_gram51_run0Rows.map Grid.ofRows
private theorem box29424_7_gram51_run0_eq : (box29424_7_gram50_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042)) = box29424_7_gram51_run0 := by decide +kernel

private theorem box29424_7_gram51_run : box29424_7_gram50_left.bind (run row29424Orientation.signs 8 0x31203240324121402170714070626042) = box29424_7_gram51_run0 :=
  box29424_7_gram51_run0_eq

def box29424_7_gram51 : Tree 12 := .close 8 0x31203240324121402170714070626042
private theorem box29424_7_gram51_checked : box29424_7_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram51_run (by decide +kernel)

private def box29424_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram50_right.bind (run row29424Orientation.signs 4 0x4321324021403210))).map Grid.toRows)
private def box29424_7_gram52_run0 : Option (Grid 12) := box29424_7_gram52_run0Rows.map Grid.ofRows
private theorem box29424_7_gram52_run0_eq : (box29424_7_gram50_right.bind (run row29424Orientation.signs 4 0x4321324021403210)) = box29424_7_gram52_run0 := by decide +kernel

private theorem box29424_7_gram52_run : box29424_7_gram50_right.bind (run row29424Orientation.signs 4 0x4321324021403210) = box29424_7_gram52_run0 :=
  box29424_7_gram52_run0_eq

def box29424_7_gram52 : Tree 12 := .close 4 0x4321324021403210
private theorem box29424_7_gram52_checked : box29424_7_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram52_run (by decide +kernel)

def box29424_7_gram50 : Tree 12 := .split 6 0x217071407062603161746074 2 4 (-61681340397250) box29424_7_gram51 box29424_7_gram52
private theorem box29424_7_gram50_checked : box29424_7_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram50_run box29424_7_gram50_left_eq box29424_7_gram50_right_eq box29424_7_gram51_checked box29424_7_gram52_checked

def box29424_7_gram46 : Tree 12 := .split 1 0x7642 0 8 (164001563209844) box29424_7_gram47 box29424_7_gram50
theorem box29424_7_gram46_checked : box29424_7_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram46_run box29424_7_gram46_left_eq box29424_7_gram46_right_eq box29424_7_gram47_checked box29424_7_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

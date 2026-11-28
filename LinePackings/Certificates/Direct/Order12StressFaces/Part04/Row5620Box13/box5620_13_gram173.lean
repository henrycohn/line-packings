module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296))).map Grid.toRows)
private def box5620_13_gram173_run0 : Option (Grid 12) := box5620_13_gram173_run0Rows.map Grid.ofRows
private theorem box5620_13_gram173_run0_eq : (box5620_13_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296)) = box5620_13_gram173_run0 := by decide +kernel

private theorem box5620_13_gram173_run : box5620_13_gram105_right.bind (run row5620Orientation.signs 7 0x3210213032102130321021303296) = box5620_13_gram173_run0 :=
  box5620_13_gram173_run0_eq

private def box5620_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram173_run0 0 0 7 9 (-73001715535640) false).map Grid.toRows)
private def box5620_13_gram173_left : Option (Grid 12) := box5620_13_gram173_leftRows.map Grid.ofRows
private theorem box5620_13_gram173_left_eq : splitChild? row5620Orientation.signs box5620_13_gram173_run0 0 0 7 9 (-73001715535640) false = box5620_13_gram173_left := by decide +kernel

private def box5620_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram173_run0 0 0 7 9 (-73001715535640) true).map Grid.toRows)
private def box5620_13_gram173_right : Option (Grid 12) := box5620_13_gram173_rightRows.map Grid.ofRows
private theorem box5620_13_gram173_right_eq : splitChild? row5620Orientation.signs box5620_13_gram173_run0 0 0 7 9 (-73001715535640) true = box5620_13_gram173_right := by decide +kernel

private def box5620_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram173_left.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293))).map Grid.toRows)
private def box5620_13_gram174_run0 : Option (Grid 12) := box5620_13_gram174_run0Rows.map Grid.ofRows
private theorem box5620_13_gram174_run0_eq : (box5620_13_gram173_left.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293)) = box5620_13_gram174_run0 := by decide +kernel

private def box5620_13_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram174_run0.bind (run row5620Orientation.signs 1 0x8293))).map Grid.toRows)
private def box5620_13_gram174_run8 : Option (Grid 12) := box5620_13_gram174_run8Rows.map Grid.ofRows
private theorem box5620_13_gram174_run8_eq : (box5620_13_gram174_run0.bind (run row5620Orientation.signs 1 0x8293)) = box5620_13_gram174_run8 := by decide +kernel

private theorem box5620_13_gram174_run : box5620_13_gram173_left.bind (run row5620Orientation.signs 9 0x829391329321819491848162983291328293) = box5620_13_gram174_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x829391329321819491848162983291328293 box5620_13_gram174_run0_eq (box5620_13_gram174_run8_eq)

private def box5620_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram174_run8 0 0 1 9 (59980765191485) false).map Grid.toRows)
private def box5620_13_gram174_left : Option (Grid 12) := box5620_13_gram174_leftRows.map Grid.ofRows
private theorem box5620_13_gram174_left_eq : splitChild? row5620Orientation.signs box5620_13_gram174_run8 0 0 1 9 (59980765191485) false = box5620_13_gram174_left := by decide +kernel

private def box5620_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram174_run8 0 0 1 9 (59980765191485) true).map Grid.toRows)
private def box5620_13_gram174_right : Option (Grid 12) := box5620_13_gram174_rightRows.map Grid.ofRows
private theorem box5620_13_gram174_right_eq : splitChild? row5620Orientation.signs box5620_13_gram174_run8 0 0 1 9 (59980765191485) true = box5620_13_gram174_right := by decide +kernel

private def box5620_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram174_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321))).map Grid.toRows)
private def box5620_13_gram175_run0 : Option (Grid 12) := box5620_13_gram175_run0Rows.map Grid.ofRows
private theorem box5620_13_gram175_run0_eq : (box5620_13_gram174_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321)) = box5620_13_gram175_run0 := by decide +kernel

private def box5620_13_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram175_run0.bind (run row5620Orientation.signs 3 0x218681946193))).map Grid.toRows)
private def box5620_13_gram175_run8 : Option (Grid 12) := box5620_13_gram175_run8Rows.map Grid.ofRows
private theorem box5620_13_gram175_run8_eq : (box5620_13_gram175_run0.bind (run row5620Orientation.signs 3 0x218681946193)) = box5620_13_gram175_run8 := by decide +kernel

private theorem box5620_13_gram175_run : box5620_13_gram174_left.bind (run row5620Orientation.signs 11 0x21868194619321939263936298329132329192319321) = box5620_13_gram175_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x21868194619321939263936298329132329192319321 box5620_13_gram175_run0_eq (box5620_13_gram175_run8_eq)

def box5620_13_gram175 : Tree 12 := .close 11 0x21868194619321939263936298329132329192319321
private theorem box5620_13_gram175_checked : box5620_13_gram175.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram174_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram175_run (by decide +kernel)

private def box5620_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram174_right.bind (run row5620Orientation.signs 5 0x32102186819498329841))).map Grid.toRows)
private def box5620_13_gram176_run0 : Option (Grid 12) := box5620_13_gram176_run0Rows.map Grid.ofRows
private theorem box5620_13_gram176_run0_eq : (box5620_13_gram174_right.bind (run row5620Orientation.signs 5 0x32102186819498329841)) = box5620_13_gram176_run0 := by decide +kernel

private theorem box5620_13_gram176_run : box5620_13_gram174_right.bind (run row5620Orientation.signs 5 0x32102186819498329841) = box5620_13_gram176_run0 :=
  box5620_13_gram176_run0_eq

def box5620_13_gram176 : Tree 12 := .close 5 0x32102186819498329841
private theorem box5620_13_gram176_checked : box5620_13_gram176.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram174_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram176_run (by decide +kernel)

def box5620_13_gram174 : Tree 12 := .split 9 0x829391329321819491848162983291328293 1 9 (59980765191485) box5620_13_gram175 box5620_13_gram176
private theorem box5620_13_gram174_checked : box5620_13_gram174.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram173_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram174_run box5620_13_gram174_left_eq box5620_13_gram174_right_eq box5620_13_gram175_checked box5620_13_gram176_checked

private def box5620_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram173_right.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293))).map Grid.toRows)
private def box5620_13_gram177_run0 : Option (Grid 12) := box5620_13_gram177_run0Rows.map Grid.ofRows
private theorem box5620_13_gram177_run0_eq : (box5620_13_gram173_right.bind (run row5620Orientation.signs 8 0x829391329321819491848162983291328293)) = box5620_13_gram177_run0 := by decide +kernel

private def box5620_13_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram177_run0.bind (run row5620Orientation.signs 1 0x8293))).map Grid.toRows)
private def box5620_13_gram177_run8 : Option (Grid 12) := box5620_13_gram177_run8Rows.map Grid.ofRows
private theorem box5620_13_gram177_run8_eq : (box5620_13_gram177_run0.bind (run row5620Orientation.signs 1 0x8293)) = box5620_13_gram177_run8 := by decide +kernel

private theorem box5620_13_gram177_run : box5620_13_gram173_right.bind (run row5620Orientation.signs 9 0x829391329321819491848162983291328293) = box5620_13_gram177_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x829391329321819491848162983291328293 box5620_13_gram177_run0_eq (box5620_13_gram177_run8_eq)

private def box5620_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram177_run8 0 0 1 9 (59980765191485) false).map Grid.toRows)
private def box5620_13_gram177_left : Option (Grid 12) := box5620_13_gram177_leftRows.map Grid.ofRows
private theorem box5620_13_gram177_left_eq : splitChild? row5620Orientation.signs box5620_13_gram177_run8 0 0 1 9 (59980765191485) false = box5620_13_gram177_left := by decide +kernel

private def box5620_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram177_run8 0 0 1 9 (59980765191485) true).map Grid.toRows)
private def box5620_13_gram177_right : Option (Grid 12) := box5620_13_gram177_rightRows.map Grid.ofRows
private theorem box5620_13_gram177_right_eq : splitChild? row5620Orientation.signs box5620_13_gram177_run8 0 0 1 9 (59980765191485) true = box5620_13_gram177_right := by decide +kernel

private def box5620_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram177_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321))).map Grid.toRows)
private def box5620_13_gram178_run0 : Option (Grid 12) := box5620_13_gram178_run0Rows.map Grid.ofRows
private theorem box5620_13_gram178_run0_eq : (box5620_13_gram177_left.bind (run row5620Orientation.signs 8 0x21868194619321939263936298329132329192319321)) = box5620_13_gram178_run0 := by decide +kernel

private def box5620_13_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram178_run0.bind (run row5620Orientation.signs 3 0x218681946193))).map Grid.toRows)
private def box5620_13_gram178_run8 : Option (Grid 12) := box5620_13_gram178_run8Rows.map Grid.ofRows
private theorem box5620_13_gram178_run8_eq : (box5620_13_gram178_run0.bind (run row5620Orientation.signs 3 0x218681946193)) = box5620_13_gram178_run8 := by decide +kernel

private theorem box5620_13_gram178_run : box5620_13_gram177_left.bind (run row5620Orientation.signs 11 0x21868194619321939263936298329132329192319321) = box5620_13_gram178_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x21868194619321939263936298329132329192319321 box5620_13_gram178_run0_eq (box5620_13_gram178_run8_eq)

def box5620_13_gram178 : Tree 12 := .close 11 0x21868194619321939263936298329132329192319321
private theorem box5620_13_gram178_checked : box5620_13_gram178.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram177_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram178_run (by decide +kernel)

private def box5620_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram177_right.bind (run row5620Orientation.signs 5 0x32102186819498329841))).map Grid.toRows)
private def box5620_13_gram179_run0 : Option (Grid 12) := box5620_13_gram179_run0Rows.map Grid.ofRows
private theorem box5620_13_gram179_run0_eq : (box5620_13_gram177_right.bind (run row5620Orientation.signs 5 0x32102186819498329841)) = box5620_13_gram179_run0 := by decide +kernel

private theorem box5620_13_gram179_run : box5620_13_gram177_right.bind (run row5620Orientation.signs 5 0x32102186819498329841) = box5620_13_gram179_run0 :=
  box5620_13_gram179_run0_eq

def box5620_13_gram179 : Tree 12 := .close 5 0x32102186819498329841
private theorem box5620_13_gram179_checked : box5620_13_gram179.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram177_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram179_run (by decide +kernel)

def box5620_13_gram177 : Tree 12 := .split 9 0x829391329321819491848162983291328293 1 9 (59980765191485) box5620_13_gram178 box5620_13_gram179
private theorem box5620_13_gram177_checked : box5620_13_gram177.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram177_run box5620_13_gram177_left_eq box5620_13_gram177_right_eq box5620_13_gram178_checked box5620_13_gram179_checked

def box5620_13_gram173 : Tree 12 := .split 7 0x3210213032102130321021303296 7 9 (-73001715535640) box5620_13_gram174 box5620_13_gram177
theorem box5620_13_gram173_checked : box5620_13_gram173.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram105_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram173_run box5620_13_gram173_left_eq box5620_13_gram173_right_eq box5620_13_gram174_checked box5620_13_gram177_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

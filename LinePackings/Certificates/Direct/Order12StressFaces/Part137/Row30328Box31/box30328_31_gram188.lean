module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7))).map Grid.toRows)
private def box30328_31_gram188_run0 : Option (Grid 12) := box30328_31_gram188_run0Rows.map Grid.ofRows
private theorem box30328_31_gram188_run0_eq : (box30328_31_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7)) = box30328_31_gram188_run0 := by decide +kernel

private theorem box30328_31_gram188_run : box30328_31_gram2_right.bind (run row30328Orientation.signs 4 0x876565b775a665a7) = box30328_31_gram188_run0 :=
  box30328_31_gram188_run0_eq

private def box30328_31_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram188_run0 0 0 0 5 (75244292508352) false).map Grid.toRows)
private def box30328_31_gram188_left : Option (Grid 12) := box30328_31_gram188_leftRows.map Grid.ofRows
private theorem box30328_31_gram188_left_eq : splitChild? row30328Orientation.signs box30328_31_gram188_run0 0 0 0 5 (75244292508352) false = box30328_31_gram188_left := by decide +kernel

private def box30328_31_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram188_run0 0 0 0 5 (75244292508352) true).map Grid.toRows)
private def box30328_31_gram188_right : Option (Grid 12) := box30328_31_gram188_rightRows.map Grid.ofRows
private theorem box30328_31_gram188_right_eq : splitChild? row30328Orientation.signs box30328_31_gram188_run0 0 0 0 5 (75244292508352) true = box30328_31_gram188_right := by decide +kernel

private def box30328_31_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram188_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150))).map Grid.toRows)
private def box30328_31_gram189_run0 : Option (Grid 12) := box30328_31_gram189_run0Rows.map Grid.ofRows
private theorem box30328_31_gram189_run0_eq : (box30328_31_gram188_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150)) = box30328_31_gram189_run0 := by decide +kernel

private theorem box30328_31_gram189_run : box30328_31_gram188_left.bind (run row30328Orientation.signs 6 0x205121505021215050212150) = box30328_31_gram189_run0 :=
  box30328_31_gram189_run0_eq

def box30328_31_gram189 : Tree 12 := .close 6 0x205121505021215050212150
private theorem box30328_31_gram189_checked : box30328_31_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram189_run (by decide +kernel)

private def box30328_31_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram188_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_31_gram190_run0 : Option (Grid 12) := box30328_31_gram190_run0Rows.map Grid.ofRows
private theorem box30328_31_gram190_run0_eq : (box30328_31_gram188_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_31_gram190_run0 := by decide +kernel

private theorem box30328_31_gram190_run : box30328_31_gram188_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_31_gram190_run0 :=
  box30328_31_gram190_run0_eq

private def box30328_31_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram190_run0 0 0 0 7 (75244292508352) false).map Grid.toRows)
private def box30328_31_gram190_left : Option (Grid 12) := box30328_31_gram190_leftRows.map Grid.ofRows
private theorem box30328_31_gram190_left_eq : splitChild? row30328Orientation.signs box30328_31_gram190_run0 0 0 0 7 (75244292508352) false = box30328_31_gram190_left := by decide +kernel

private def box30328_31_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram190_run0 0 0 0 7 (75244292508352) true).map Grid.toRows)
private def box30328_31_gram190_right : Option (Grid 12) := box30328_31_gram190_rightRows.map Grid.ofRows
private theorem box30328_31_gram190_right_eq : splitChild? row30328Orientation.signs box30328_31_gram190_run0 0 0 0 7 (75244292508352) true = box30328_31_gram190_right := by decide +kernel

private def box30328_31_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram190_left.bind (run row30328Orientation.signs 3 0x706560526570))).map Grid.toRows)
private def box30328_31_gram191_run0 : Option (Grid 12) := box30328_31_gram191_run0Rows.map Grid.ofRows
private theorem box30328_31_gram191_run0_eq : (box30328_31_gram190_left.bind (run row30328Orientation.signs 3 0x706560526570)) = box30328_31_gram191_run0 := by decide +kernel

private theorem box30328_31_gram191_run : box30328_31_gram190_left.bind (run row30328Orientation.signs 3 0x706560526570) = box30328_31_gram191_run0 :=
  box30328_31_gram191_run0_eq

def box30328_31_gram191 : Tree 12 := .close 3 0x706560526570
private theorem box30328_31_gram191_checked : box30328_31_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram190_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram191_run (by decide +kernel)

private def box30328_31_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram190_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_31_gram192_run0 : Option (Grid 12) := box30328_31_gram192_run0Rows.map Grid.ofRows
private theorem box30328_31_gram192_run0_eq : (box30328_31_gram190_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_31_gram192_run0 := by decide +kernel

private theorem box30328_31_gram192_run : box30328_31_gram190_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_31_gram192_run0 :=
  box30328_31_gram192_run0_eq

private def box30328_31_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram192_run0 0 0 5 7 (-94207914851440) false).map Grid.toRows)
private def box30328_31_gram192_left : Option (Grid 12) := box30328_31_gram192_leftRows.map Grid.ofRows
private theorem box30328_31_gram192_left_eq : splitChild? row30328Orientation.signs box30328_31_gram192_run0 0 0 5 7 (-94207914851440) false = box30328_31_gram192_left := by decide +kernel

private def box30328_31_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram192_run0 0 0 5 7 (-94207914851440) true).map Grid.toRows)
private def box30328_31_gram192_right : Option (Grid 12) := box30328_31_gram192_rightRows.map Grid.ofRows
private theorem box30328_31_gram192_right_eq : splitChild? row30328Orientation.signs box30328_31_gram192_run0 0 0 5 7 (-94207914851440) true = box30328_31_gram192_right := by decide +kernel

private def box30328_31_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram192_left.bind (run row30328Orientation.signs 10 0x60526570607272b5607565b7b2a672a6a6b5ba75))).map Grid.toRows)
private def box30328_31_gram193_run0 : Option (Grid 12) := box30328_31_gram193_run0Rows.map Grid.ofRows
private theorem box30328_31_gram193_run0_eq : (box30328_31_gram192_left.bind (run row30328Orientation.signs 10 0x60526570607272b5607565b7b2a672a6a6b5ba75)) = box30328_31_gram193_run0 := by decide +kernel

private theorem box30328_31_gram193_run : box30328_31_gram192_left.bind (run row30328Orientation.signs 10 0x60526570607272b5607565b7b2a672a6a6b5ba75) = box30328_31_gram193_run0 :=
  box30328_31_gram193_run0_eq

def box30328_31_gram193 : Tree 12 := .close 10 0x60526570607272b5607565b7b2a672a6a6b5ba75
private theorem box30328_31_gram193_checked : box30328_31_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram193_run (by decide +kernel)

private def box30328_31_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram192_right.bind (run row30328Orientation.signs 3 0x807580738750))).map Grid.toRows)
private def box30328_31_gram194_run0 : Option (Grid 12) := box30328_31_gram194_run0Rows.map Grid.ofRows
private theorem box30328_31_gram194_run0_eq : (box30328_31_gram192_right.bind (run row30328Orientation.signs 3 0x807580738750)) = box30328_31_gram194_run0 := by decide +kernel

private theorem box30328_31_gram194_run : box30328_31_gram192_right.bind (run row30328Orientation.signs 3 0x807580738750) = box30328_31_gram194_run0 :=
  box30328_31_gram194_run0_eq

def box30328_31_gram194 : Tree 12 := .close 3 0x807580738750
private theorem box30328_31_gram194_checked : box30328_31_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram194_run (by decide +kernel)

def box30328_31_gram192 : Tree 12 := .split 1 0x8073 5 7 (-94207914851440) box30328_31_gram193 box30328_31_gram194
private theorem box30328_31_gram192_checked : box30328_31_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram190_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram192_run box30328_31_gram192_left_eq box30328_31_gram192_right_eq box30328_31_gram193_checked box30328_31_gram194_checked

def box30328_31_gram190 : Tree 12 := .split 1 0x6052 0 7 (75244292508352) box30328_31_gram191 box30328_31_gram192
private theorem box30328_31_gram190_checked : box30328_31_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram190_run box30328_31_gram190_left_eq box30328_31_gram190_right_eq box30328_31_gram191_checked box30328_31_gram192_checked

def box30328_31_gram188 : Tree 12 := .split 4 0x876565b775a665a7 0 5 (75244292508352) box30328_31_gram189 box30328_31_gram190
theorem box30328_31_gram188_checked : box30328_31_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram188_run box30328_31_gram188_left_eq box30328_31_gram188_right_eq box30328_31_gram189_checked box30328_31_gram190_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

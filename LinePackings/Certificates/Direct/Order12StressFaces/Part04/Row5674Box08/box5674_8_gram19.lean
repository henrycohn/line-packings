module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_8_gram19_run : box5674_8_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram3_right

private def box5674_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram3_right 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5674_8_gram19_left : Option (Grid 12) := box5674_8_gram19_leftRows.map Grid.ofRows
private theorem box5674_8_gram19_left_eq : splitChild? row5674Orientation.signs box5674_8_gram3_right 0 0 1 9 (64666156701617) false = box5674_8_gram19_left := by decide +kernel

private def box5674_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram3_right 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5674_8_gram19_right : Option (Grid 12) := box5674_8_gram19_rightRows.map Grid.ofRows
private theorem box5674_8_gram19_right_eq : splitChild? row5674Orientation.signs box5674_8_gram3_right 0 0 1 9 (64666156701617) true = box5674_8_gram19_right := by decide +kernel

private theorem box5674_8_gram20_run : box5674_8_gram19_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram19_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram19_left

private def box5674_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram19_left 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5674_8_gram20_left : Option (Grid 12) := box5674_8_gram20_leftRows.map Grid.ofRows
private theorem box5674_8_gram20_left_eq : splitChild? row5674Orientation.signs box5674_8_gram19_left 0 0 3 9 (-167719813483758) false = box5674_8_gram20_left := by decide +kernel

private def box5674_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram19_left 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5674_8_gram20_right : Option (Grid 12) := box5674_8_gram20_rightRows.map Grid.ofRows
private theorem box5674_8_gram20_right_eq : splitChild? row5674Orientation.signs box5674_8_gram19_left 0 0 3 9 (-167719813483758) true = box5674_8_gram20_right := by decide +kernel

private def box5674_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram20_left.bind (run row5674Orientation.signs 8 0x429090434031439191737163a063a697a397769340939063))).map Grid.toRows)
private def box5674_8_gram21_run0 : Option (Grid 12) := box5674_8_gram21_run0Rows.map Grid.ofRows
private theorem box5674_8_gram21_run0_eq : (box5674_8_gram20_left.bind (run row5674Orientation.signs 8 0x429090434031439191737163a063a697a397769340939063)) = box5674_8_gram21_run0 := by decide +kernel

private def box5674_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram21_run0.bind (run row5674Orientation.signs 4 0x4290904340314391))).map Grid.toRows)
private def box5674_8_gram21_run8 : Option (Grid 12) := box5674_8_gram21_run8Rows.map Grid.ofRows
private theorem box5674_8_gram21_run8_eq : (box5674_8_gram21_run0.bind (run row5674Orientation.signs 4 0x4290904340314391)) = box5674_8_gram21_run8 := by decide +kernel

private theorem box5674_8_gram21_run : box5674_8_gram20_left.bind (run row5674Orientation.signs 12 0x429090434031439191737163a063a697a397769340939063) = box5674_8_gram21_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x429090434031439191737163a063a697a397769340939063 box5674_8_gram21_run0_eq (box5674_8_gram21_run8_eq)

private def box5674_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram21_run8 0 0 7 9 (-137782141837352) false).map Grid.toRows)
private def box5674_8_gram21_left : Option (Grid 12) := box5674_8_gram21_leftRows.map Grid.ofRows
private theorem box5674_8_gram21_left_eq : splitChild? row5674Orientation.signs box5674_8_gram21_run8 0 0 7 9 (-137782141837352) false = box5674_8_gram21_left := by decide +kernel

private def box5674_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram21_run8 0 0 7 9 (-137782141837352) true).map Grid.toRows)
private def box5674_8_gram21_right : Option (Grid 12) := box5674_8_gram21_rightRows.map Grid.ofRows
private theorem box5674_8_gram21_right_eq : splitChild? row5674Orientation.signs box5674_8_gram21_run8 0 0 7 9 (-137782141837352) true = box5674_8_gram21_right := by decide +kernel

private def box5674_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram21_left.bind (run row5674Orientation.signs 8 0xb184b432b291b184b43242304291819498a7))).map Grid.toRows)
private def box5674_8_gram22_run0 : Option (Grid 12) := box5674_8_gram22_run0Rows.map Grid.ofRows
private theorem box5674_8_gram22_run0_eq : (box5674_8_gram21_left.bind (run row5674Orientation.signs 8 0xb184b432b291b184b43242304291819498a7)) = box5674_8_gram22_run0 := by decide +kernel

private def box5674_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram22_run0.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_8_gram22_run8 : Option (Grid 12) := box5674_8_gram22_run8Rows.map Grid.ofRows
private theorem box5674_8_gram22_run8_eq : (box5674_8_gram22_run0.bind (run row5674Orientation.signs 1 0xb184)) = box5674_8_gram22_run8 := by decide +kernel

private theorem box5674_8_gram22_run : box5674_8_gram21_left.bind (run row5674Orientation.signs 9 0xb184b432b291b184b43242304291819498a7) = box5674_8_gram22_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb184b432b291b184b43242304291819498a7 box5674_8_gram22_run0_eq (box5674_8_gram22_run8_eq)

private def box5674_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram22_run8 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5674_8_gram22_left : Option (Grid 12) := box5674_8_gram22_leftRows.map Grid.ofRows
private theorem box5674_8_gram22_left_eq : splitChild? row5674Orientation.signs box5674_8_gram22_run8 0 0 3 9 (-187416309892333) false = box5674_8_gram22_left := by decide +kernel

private def box5674_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram22_run8 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5674_8_gram22_right : Option (Grid 12) := box5674_8_gram22_rightRows.map Grid.ofRows
private theorem box5674_8_gram22_right_eq : splitChild? row5674Orientation.signs box5674_8_gram22_run8 0 0 3 9 (-187416309892333) true = box5674_8_gram22_right := by decide +kernel

private def box5674_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram22_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram23_run0 : Option (Grid 12) := box5674_8_gram23_run0Rows.map Grid.ofRows
private theorem box5674_8_gram23_run0_eq : (box5674_8_gram22_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram23_run0 := by decide +kernel

private theorem box5674_8_gram23_run : box5674_8_gram22_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram23_run0 :=
  box5674_8_gram23_run0_eq

def box5674_8_gram23 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram23_checked : box5674_8_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram23_run (by decide +kernel)

private def box5674_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram22_right.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a193917371639043b162b29192612190a697a39776939063b932))).map Grid.toRows)
private def box5674_8_gram24_run0 : Option (Grid 12) := box5674_8_gram24_run0Rows.map Grid.ofRows
private theorem box5674_8_gram24_run0_eq : (box5674_8_gram22_right.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a193917371639043b162b29192612190a697a39776939063b932)) = box5674_8_gram24_run0 := by decide +kernel

private def box5674_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram24_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a193917371639043b162))).map Grid.toRows)
private def box5674_8_gram24_run8 : Option (Grid 12) := box5674_8_gram24_run8Rows.map Grid.ofRows
private theorem box5674_8_gram24_run8_eq : (box5674_8_gram24_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a193917371639043b162)) = box5674_8_gram24_run8 := by decide +kernel

private def box5674_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram24_run8.bind (run row5674Orientation.signs 5 0x92a5a291926195212190))).map Grid.toRows)
private def box5674_8_gram24_run16 : Option (Grid 12) := box5674_8_gram24_run16Rows.map Grid.ofRows
private theorem box5674_8_gram24_run16_eq : (box5674_8_gram24_run8.bind (run row5674Orientation.signs 5 0x92a5a291926195212190)) = box5674_8_gram24_run16 := by decide +kernel

private theorem box5674_8_gram24_run : box5674_8_gram22_right.bind (run row5674Orientation.signs 21 0x92a5a29192619521219051a9a17651b3a193917371639043b162b29192612190a697a39776939063b932) = box5674_8_gram24_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x92a5a29192619521219051a9a17651b3a193917371639043b162b29192612190a697a39776939063b932 box5674_8_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x92a5a29192619521219051a9a17651b3a193917371639043b162 box5674_8_gram24_run8_eq (box5674_8_gram24_run16_eq))

def box5674_8_gram24 : Tree 12 := .close 21 0x92a5a29192619521219051a9a17651b3a193917371639043b162b29192612190a697a39776939063b932
private theorem box5674_8_gram24_checked : box5674_8_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram24_run (by decide +kernel)

def box5674_8_gram22 : Tree 12 := .split 9 0xb184b432b291b184b43242304291819498a7 3 9 (-187416309892333) box5674_8_gram23 box5674_8_gram24
private theorem box5674_8_gram22_checked : box5674_8_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram22_run box5674_8_gram22_left_eq box5674_8_gram22_right_eq box5674_8_gram23_checked box5674_8_gram24_checked

private def box5674_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram21_right.bind (run row5674Orientation.signs 8 0xa295a16395a29261a697a397a297769391737290))).map Grid.toRows)
private def box5674_8_gram25_run0 : Option (Grid 12) := box5674_8_gram25_run0Rows.map Grid.ofRows
private theorem box5674_8_gram25_run0_eq : (box5674_8_gram21_right.bind (run row5674Orientation.signs 8 0xa295a16395a29261a697a397a297769391737290)) = box5674_8_gram25_run0 := by decide +kernel

private def box5674_8_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram25_run0.bind (run row5674Orientation.signs 2 0xa295a163))).map Grid.toRows)
private def box5674_8_gram25_run8 : Option (Grid 12) := box5674_8_gram25_run8Rows.map Grid.ofRows
private theorem box5674_8_gram25_run8_eq : (box5674_8_gram25_run0.bind (run row5674Orientation.signs 2 0xa295a163)) = box5674_8_gram25_run8 := by decide +kernel

private theorem box5674_8_gram25_run : box5674_8_gram21_right.bind (run row5674Orientation.signs 10 0xa295a16395a29261a697a397a297769391737290) = box5674_8_gram25_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa295a16395a29261a697a397a297769391737290 box5674_8_gram25_run0_eq (box5674_8_gram25_run8_eq)

private def box5674_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram25_run8 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5674_8_gram25_left : Option (Grid 12) := box5674_8_gram25_leftRows.map Grid.ofRows
private theorem box5674_8_gram25_left_eq : splitChild? row5674Orientation.signs box5674_8_gram25_run8 0 0 3 9 (-187416309892333) false = box5674_8_gram25_left := by decide +kernel

private def box5674_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram25_run8 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5674_8_gram25_right : Option (Grid 12) := box5674_8_gram25_rightRows.map Grid.ofRows
private theorem box5674_8_gram25_right_eq : splitChild? row5674Orientation.signs box5674_8_gram25_run8 0 0 3 9 (-187416309892333) true = box5674_8_gram25_right := by decide +kernel

private def box5674_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram25_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram26_run0 : Option (Grid 12) := box5674_8_gram26_run0Rows.map Grid.ofRows
private theorem box5674_8_gram26_run0_eq : (box5674_8_gram25_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram26_run0 := by decide +kernel

private theorem box5674_8_gram26_run : box5674_8_gram25_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram26_run0 :=
  box5674_8_gram26_run0_eq

def box5674_8_gram26 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram26_checked : box5674_8_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram26_run (by decide +kernel)

private def box5674_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram25_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043))).map Grid.toRows)
private def box5674_8_gram27_run0 : Option (Grid 12) := box5674_8_gram27_run0Rows.map Grid.ofRows
private theorem box5674_8_gram27_run0_eq : (box5674_8_gram25_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043)) = box5674_8_gram27_run0 := by decide +kernel

private def box5674_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190))).map Grid.toRows)
private def box5674_8_gram27_run8 : Option (Grid 12) := box5674_8_gram27_run8Rows.map Grid.ofRows
private theorem box5674_8_gram27_run8_eq : (box5674_8_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190)) = box5674_8_gram27_run8 := by decide +kernel

private def box5674_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163))).map Grid.toRows)
private def box5674_8_gram27_run16 : Option (Grid 12) := box5674_8_gram27_run16Rows.map Grid.ofRows
private theorem box5674_8_gram27_run16_eq : (box5674_8_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a193a1737163)) = box5674_8_gram27_run16 := by decide +kernel

private def box5674_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram27_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_8_gram27_run24 : Option (Grid 12) := box5674_8_gram27_run24Rows.map Grid.ofRows
private theorem box5674_8_gram27_run24_eq : (box5674_8_gram27_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_8_gram27_run24 := by decide +kernel

private theorem box5674_8_gram27_run : box5674_8_gram25_right.bind (run row5674Orientation.signs 25 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043) = box5674_8_gram27_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043 box5674_8_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190 box5674_8_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a29595a2a29175907290a193a1737163 box5674_8_gram27_run16_eq (box5674_8_gram27_run24_eq)))

def box5674_8_gram27 : Tree 12 := .close 25 0x72a5a29595a2a29175907290a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043
private theorem box5674_8_gram27_checked : box5674_8_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram27_run (by decide +kernel)

def box5674_8_gram25 : Tree 12 := .split 10 0xa295a16395a29261a697a397a297769391737290 3 9 (-187416309892333) box5674_8_gram26 box5674_8_gram27
private theorem box5674_8_gram25_checked : box5674_8_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram25_run box5674_8_gram25_left_eq box5674_8_gram25_right_eq box5674_8_gram26_checked box5674_8_gram27_checked

def box5674_8_gram21 : Tree 12 := .split 12 0x429090434031439191737163a063a697a397769340939063 7 9 (-137782141837352) box5674_8_gram22 box5674_8_gram25
private theorem box5674_8_gram21_checked : box5674_8_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram21_run box5674_8_gram21_left_eq box5674_8_gram21_right_eq box5674_8_gram22_checked box5674_8_gram25_checked

private def box5674_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram20_right.bind (run row5674Orientation.signs 3 0xb3969063b932))).map Grid.toRows)
private def box5674_8_gram28_run0 : Option (Grid 12) := box5674_8_gram28_run0Rows.map Grid.ofRows
private theorem box5674_8_gram28_run0_eq : (box5674_8_gram20_right.bind (run row5674Orientation.signs 3 0xb3969063b932)) = box5674_8_gram28_run0 := by decide +kernel

private theorem box5674_8_gram28_run : box5674_8_gram20_right.bind (run row5674Orientation.signs 3 0xb3969063b932) = box5674_8_gram28_run0 :=
  box5674_8_gram28_run0_eq

private def box5674_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram28_run0 0 0 7 9 (-137782141837352) false).map Grid.toRows)
private def box5674_8_gram28_left : Option (Grid 12) := box5674_8_gram28_leftRows.map Grid.ofRows
private theorem box5674_8_gram28_left_eq : splitChild? row5674Orientation.signs box5674_8_gram28_run0 0 0 7 9 (-137782141837352) false = box5674_8_gram28_left := by decide +kernel

private def box5674_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram28_run0 0 0 7 9 (-137782141837352) true).map Grid.toRows)
private def box5674_8_gram28_right : Option (Grid 12) := box5674_8_gram28_rightRows.map Grid.ofRows
private theorem box5674_8_gram28_right_eq : splitChild? row5674Orientation.signs box5674_8_gram28_run0 0 0 7 9 (-137782141837352) true = box5674_8_gram28_right := by decide +kernel

private def box5674_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram28_left.bind (run row5674Orientation.signs 4 0xa063a697a397b263))).map Grid.toRows)
private def box5674_8_gram29_run0 : Option (Grid 12) := box5674_8_gram29_run0Rows.map Grid.ofRows
private theorem box5674_8_gram29_run0_eq : (box5674_8_gram28_left.bind (run row5674Orientation.signs 4 0xa063a697a397b263)) = box5674_8_gram29_run0 := by decide +kernel

private theorem box5674_8_gram29_run : box5674_8_gram28_left.bind (run row5674Orientation.signs 4 0xa063a697a397b263) = box5674_8_gram29_run0 :=
  box5674_8_gram29_run0_eq

private def box5674_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram29_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5674_8_gram29_left : Option (Grid 12) := box5674_8_gram29_leftRows.map Grid.ofRows
private theorem box5674_8_gram29_left_eq : splitChild? row5674Orientation.signs box5674_8_gram29_run0 0 0 1 9 (43448595549854) false = box5674_8_gram29_left := by decide +kernel

private def box5674_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram29_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5674_8_gram29_right : Option (Grid 12) := box5674_8_gram29_rightRows.map Grid.ofRows
private theorem box5674_8_gram29_right_eq : splitChild? row5674Orientation.signs box5674_8_gram29_run0 0 0 1 9 (43448595549854) true = box5674_8_gram29_right := by decide +kernel

private def box5674_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram29_left.bind (run row5674Orientation.signs 4 0x8041403143919261))).map Grid.toRows)
private def box5674_8_gram30_run0 : Option (Grid 12) := box5674_8_gram30_run0Rows.map Grid.ofRows
private theorem box5674_8_gram30_run0_eq : (box5674_8_gram29_left.bind (run row5674Orientation.signs 4 0x8041403143919261)) = box5674_8_gram30_run0 := by decide +kernel

private theorem box5674_8_gram30_run : box5674_8_gram29_left.bind (run row5674Orientation.signs 4 0x8041403143919261) = box5674_8_gram30_run0 :=
  box5674_8_gram30_run0_eq

private def box5674_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram30_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram30_left : Option (Grid 12) := box5674_8_gram30_leftRows.map Grid.ofRows
private theorem box5674_8_gram30_left_eq : splitChild? row5674Orientation.signs box5674_8_gram30_run0 0 0 3 9 (-148023317075183) false = box5674_8_gram30_left := by decide +kernel

private def box5674_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram30_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram30_right : Option (Grid 12) := box5674_8_gram30_rightRows.map Grid.ofRows
private theorem box5674_8_gram30_right_eq : splitChild? row5674Orientation.signs box5674_8_gram30_run0 0 0 3 9 (-148023317075183) true = box5674_8_gram30_right := by decide +kernel

private def box5674_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram30_left.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a2926132612190a397b3967693a293a1939063))).map Grid.toRows)
private def box5674_8_gram31_run0 : Option (Grid 12) := box5674_8_gram31_run0Rows.map Grid.ofRows
private theorem box5674_8_gram31_run0_eq : (box5674_8_gram30_left.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a2926132612190a397b3967693a293a1939063)) = box5674_8_gram31_run0 := by decide +kernel

private def box5674_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram31_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a29261))).map Grid.toRows)
private def box5674_8_gram31_run8 : Option (Grid 12) := box5674_8_gram31_run8Rows.map Grid.ofRows
private theorem box5674_8_gram31_run8_eq : (box5674_8_gram31_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a29261)) = box5674_8_gram31_run8 := by decide +kernel

private def box5674_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram31_run8.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295))).map Grid.toRows)
private def box5674_8_gram31_run16 : Option (Grid 12) := box5674_8_gram31_run16Rows.map Grid.ofRows
private theorem box5674_8_gram31_run16_eq : (box5674_8_gram31_run8.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295)) = box5674_8_gram31_run16 := by decide +kernel

private def box5674_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram31_run16.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b3))).map Grid.toRows)
private def box5674_8_gram31_run24 : Option (Grid 12) := box5674_8_gram31_run24Rows.map Grid.ofRows
private theorem box5674_8_gram31_run24_eq : (box5674_8_gram31_run16.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a1b351b3)) = box5674_8_gram31_run24 := by decide +kernel

private theorem box5674_8_gram31_run : box5674_8_gram30_left.bind (run row5674Orientation.signs 32 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a2926132612190a397b3967693a293a1939063) = box5674_8_gram31_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a2926132612190a397b3967693a293a1939063 box5674_8_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a29261 box5674_8_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295 box5674_8_gram31_run16_eq (box5674_8_gram31_run24_eq)))

def box5674_8_gram31 : Tree 12 := .close 32 0x92a5a29192619521219051a9a1b351b39063b162a1326032a2913210a176a295b2a3ba93a693a293b263716395a2926132612190a397b3967693a293a1939063
private theorem box5674_8_gram31_checked : box5674_8_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram31_run (by decide +kernel)

private def box5674_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram30_right.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba93a293b43232914290213043104210a39732968194409190319870))).map Grid.toRows)
private def box5674_8_gram32_run0 : Option (Grid 12) := box5674_8_gram32_run0Rows.map Grid.ofRows
private theorem box5674_8_gram32_run0_eq : (box5674_8_gram30_right.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba93a293b43232914290213043104210a39732968194409190319870)) = box5674_8_gram32_run0 := by decide +kernel

private def box5674_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram32_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba93a293b432329142902130))).map Grid.toRows)
private def box5674_8_gram32_run8 : Option (Grid 12) := box5674_8_gram32_run8Rows.map Grid.ofRows
private theorem box5674_8_gram32_run8_eq : (box5674_8_gram32_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2a3ba93a293b432329142902130)) = box5674_8_gram32_run8 := by decide +kernel

private def box5674_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram32_run8.bind (run row5674Orientation.signs 2 0x321021b6))).map Grid.toRows)
private def box5674_8_gram32_run16 : Option (Grid 12) := box5674_8_gram32_run16Rows.map Grid.ofRows
private theorem box5674_8_gram32_run16_eq : (box5674_8_gram32_run8.bind (run row5674Orientation.signs 2 0x321021b6)) = box5674_8_gram32_run16 := by decide +kernel

private theorem box5674_8_gram32_run : box5674_8_gram30_right.bind (run row5674Orientation.signs 18 0x321021b6b184b2a3ba93a293b43232914290213043104210a39732968194409190319870) = box5674_8_gram32_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x321021b6b184b2a3ba93a293b43232914290213043104210a39732968194409190319870 box5674_8_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x321021b6b184b2a3ba93a293b432329142902130 box5674_8_gram32_run8_eq (box5674_8_gram32_run16_eq))

def box5674_8_gram32 : Tree 12 := .close 18 0x321021b6b184b2a3ba93a293b43232914290213043104210a39732968194409190319870
private theorem box5674_8_gram32_checked : box5674_8_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram32_run (by decide +kernel)

def box5674_8_gram30 : Tree 12 := .split 4 0x8041403143919261 3 9 (-148023317075183) box5674_8_gram31 box5674_8_gram32
private theorem box5674_8_gram30_checked : box5674_8_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram30_run box5674_8_gram30_left_eq box5674_8_gram30_right_eq box5674_8_gram31_checked box5674_8_gram32_checked

private def box5674_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram29_right.bind (run row5674Orientation.signs 5 0x98708041403180434391))).map Grid.toRows)
private def box5674_8_gram33_run0 : Option (Grid 12) := box5674_8_gram33_run0Rows.map Grid.ofRows
private theorem box5674_8_gram33_run0_eq : (box5674_8_gram29_right.bind (run row5674Orientation.signs 5 0x98708041403180434391)) = box5674_8_gram33_run0 := by decide +kernel

private theorem box5674_8_gram33_run : box5674_8_gram29_right.bind (run row5674Orientation.signs 5 0x98708041403180434391) = box5674_8_gram33_run0 :=
  box5674_8_gram33_run0_eq

private def box5674_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram33_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram33_left : Option (Grid 12) := box5674_8_gram33_leftRows.map Grid.ofRows
private theorem box5674_8_gram33_left_eq : splitChild? row5674Orientation.signs box5674_8_gram33_run0 0 0 3 9 (-148023317075183) false = box5674_8_gram33_left := by decide +kernel

private def box5674_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram33_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram33_right : Option (Grid 12) := box5674_8_gram33_rightRows.map Grid.ofRows
private theorem box5674_8_gram33_right_eq : splitChild? row5674Orientation.signs box5674_8_gram33_run0 0 0 3 9 (-148023317075183) true = box5674_8_gram33_right := by decide +kernel

private def box5674_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram33_left.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693b293a293a19390638043439140919031))).map Grid.toRows)
private def box5674_8_gram34_run0 : Option (Grid 12) := box5674_8_gram34_run0Rows.map Grid.ofRows
private theorem box5674_8_gram34_run0_eq : (box5674_8_gram33_left.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693b293a293a19390638043439140919031)) = box5674_8_gram34_run0 := by decide +kernel

private def box5674_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run0.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693))).map Grid.toRows)
private def box5674_8_gram34_run8 : Option (Grid 12) := box5674_8_gram34_run8Rows.map Grid.ofRows
private theorem box5674_8_gram34_run8_eq : (box5674_8_gram34_run0.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693)) = box5674_8_gram34_run8 := by decide +kernel

private def box5674_8_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run8.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b932))).map Grid.toRows)
private def box5674_8_gram34_run16 : Option (Grid 12) := box5674_8_gram34_run16Rows.map Grid.ofRows
private theorem box5674_8_gram34_run16_eq : (box5674_8_gram34_run8.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b932)) = box5674_8_gram34_run16 := by decide +kernel

private def box5674_8_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run16.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396))).map Grid.toRows)
private def box5674_8_gram34_run24 : Option (Grid 12) := box5674_8_gram34_run24Rows.map Grid.ofRows
private theorem box5674_8_gram34_run24_eq : (box5674_8_gram34_run16.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396)) = box5674_8_gram34_run24 := by decide +kernel

private def box5674_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run24.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3))).map Grid.toRows)
private def box5674_8_gram34_run32 : Option (Grid 12) := box5674_8_gram34_run32Rows.map Grid.ofRows
private theorem box5674_8_gram34_run32_eq : (box5674_8_gram34_run24.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3)) = box5674_8_gram34_run32 := by decide +kernel

private def box5674_8_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run32.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2))).map Grid.toRows)
private def box5674_8_gram34_run40 : Option (Grid 12) := box5674_8_gram34_run40Rows.map Grid.ofRows
private theorem box5674_8_gram34_run40_eq : (box5674_8_gram34_run32.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2)) = box5674_8_gram34_run40 := by decide +kernel

private def box5674_8_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run40.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961))).map Grid.toRows)
private def box5674_8_gram34_run48 : Option (Grid 12) := box5674_8_gram34_run48Rows.map Grid.ofRows
private theorem box5674_8_gram34_run48_eq : (box5674_8_gram34_run40.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961)) = box5674_8_gram34_run48 := by decide +kernel

private def box5674_8_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run48.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6))).map Grid.toRows)
private def box5674_8_gram34_run56 : Option (Grid 12) := box5674_8_gram34_run56Rows.map Grid.ofRows
private theorem box5674_8_gram34_run56_eq : (box5674_8_gram34_run48.bind (run row5674Orientation.signs 8 0x62b1b291b941b921b430b1302130321032a992b621b6)) = box5674_8_gram34_run56 := by decide +kernel

private def box5674_8_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram34_run56.bind (run row5674Orientation.signs 3 0x62b1b291b941))).map Grid.toRows)
private def box5674_8_gram34_run64 : Option (Grid 12) := box5674_8_gram34_run64Rows.map Grid.ofRows
private theorem box5674_8_gram34_run64_eq : (box5674_8_gram34_run56.bind (run row5674Orientation.signs 3 0x62b1b291b941)) = box5674_8_gram34_run64 := by decide +kernel

private theorem box5674_8_gram34_run : box5674_8_gram33_left.bind (run row5674Orientation.signs 67 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693b293a293a19390638043439140919031) = box5674_8_gram34_run64 :=
  run_from_eq row5674Orientation.signs 8 59 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693b293a293a19390638043439140919031 box5674_8_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 51 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693 box5674_8_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 43 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b932 box5674_8_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 35 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396 box5674_8_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 27 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3 box5674_8_gram34_run32_eq (run_from_eq row5674Orientation.signs 8 19 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2 box5674_8_gram34_run40_eq (run_from_eq row5674Orientation.signs 8 11 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961 box5674_8_gram34_run48_eq (run_from_eq row5674Orientation.signs 8 3 0x62b1b291b941b921b430b1302130321032a992b621b6 box5674_8_gram34_run56_eq (box5674_8_gram34_run64_eq))))))))

def box5674_8_gram34 : Tree 12 := .close 67 0x62b1b291b941b921b430b1302130321032a992b621b6b396a295b18495a2b062b291a291b961b031b921b430b396a295b184a1b395a2b162b062b932b430b0a6b3968194b2a3ba93b062b9326032a29198703210b396a176a295b2a3ba93a693716395a2b9324091326180412190a397a097b3967693b293a293a19390638043439140919031
private theorem box5674_8_gram34_checked : box5674_8_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram34_run (by decide +kernel)

private def box5674_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296a2b3b2a3ba93a293a193b932))).map Grid.toRows)
private def box5674_8_gram35_run0 : Option (Grid 12) := box5674_8_gram35_run0Rows.map Grid.ofRows
private theorem box5674_8_gram35_run0_eq : (box5674_8_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296a2b3b2a3ba93a293a193b932)) = box5674_8_gram35_run0 := by decide +kernel

private def box5674_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397))).map Grid.toRows)
private def box5674_8_gram35_run8 : Option (Grid 12) := box5674_8_gram35_run8Rows.map Grid.ofRows
private theorem box5674_8_gram35_run8_eq : (box5674_8_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397)) = box5674_8_gram35_run8 := by decide +kernel

private def box5674_8_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram35_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3))).map Grid.toRows)
private def box5674_8_gram35_run16 : Option (Grid 12) := box5674_8_gram35_run16Rows.map Grid.ofRows
private theorem box5674_8_gram35_run16_eq : (box5674_8_gram35_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3)) = box5674_8_gram35_run16 := by decide +kernel

private def box5674_8_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram35_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_8_gram35_run24 : Option (Grid 12) := box5674_8_gram35_run24Rows.map Grid.ofRows
private theorem box5674_8_gram35_run24_eq : (box5674_8_gram35_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2)) = box5674_8_gram35_run24 := by decide +kernel

private def box5674_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram35_run24.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3b3a2ba5295212130))).map Grid.toRows)
private def box5674_8_gram35_run32 : Option (Grid 12) := box5674_8_gram35_run32Rows.map Grid.ofRows
private theorem box5674_8_gram35_run32_eq : (box5674_8_gram35_run24.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3b3a2ba5295212130)) = box5674_8_gram35_run32 := by decide +kernel

private theorem box5674_8_gram35_run : box5674_8_gram33_right.bind (run row5674Orientation.signs 39 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296a2b3b2a3ba93a293a193b932) = box5674_8_gram35_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296a2b3b2a3ba93a293a193b932 box5674_8_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 23 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397 box5674_8_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 15 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3 box5674_8_gram35_run16_eq (run_from_eq row5674Orientation.signs 8 7 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2 box5674_8_gram35_run24_eq (box5674_8_gram35_run32_eq))))

def box5674_8_gram35 : Tree 12 := .close 39 0x92a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296a2b3b2a3ba93a293a193b932
private theorem box5674_8_gram35_checked : box5674_8_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram35_run (by decide +kernel)

def box5674_8_gram33 : Tree 12 := .split 5 0x98708041403180434391 3 9 (-148023317075183) box5674_8_gram34 box5674_8_gram35
private theorem box5674_8_gram33_checked : box5674_8_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram33_run box5674_8_gram33_left_eq box5674_8_gram33_right_eq box5674_8_gram34_checked box5674_8_gram35_checked

def box5674_8_gram29 : Tree 12 := .split 4 0xa063a697a397b263 1 9 (43448595549854) box5674_8_gram30 box5674_8_gram33
private theorem box5674_8_gram29_checked : box5674_8_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram29_run box5674_8_gram29_left_eq box5674_8_gram29_right_eq box5674_8_gram30_checked box5674_8_gram33_checked

private def box5674_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram28_right.bind (run row5674Orientation.signs 8 0xa29595a2a2937163a063a697a3977693b263))).map Grid.toRows)
private def box5674_8_gram36_run0 : Option (Grid 12) := box5674_8_gram36_run0Rows.map Grid.ofRows
private theorem box5674_8_gram36_run0_eq : (box5674_8_gram28_right.bind (run row5674Orientation.signs 8 0xa29595a2a2937163a063a697a3977693b263)) = box5674_8_gram36_run0 := by decide +kernel

private def box5674_8_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram36_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_8_gram36_run8 : Option (Grid 12) := box5674_8_gram36_run8Rows.map Grid.ofRows
private theorem box5674_8_gram36_run8_eq : (box5674_8_gram36_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_8_gram36_run8 := by decide +kernel

private theorem box5674_8_gram36_run : box5674_8_gram28_right.bind (run row5674Orientation.signs 9 0xa29595a2a2937163a063a697a3977693b263) = box5674_8_gram36_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa29595a2a2937163a063a697a3977693b263 box5674_8_gram36_run0_eq (box5674_8_gram36_run8_eq)

private def box5674_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram36_run8 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5674_8_gram36_left : Option (Grid 12) := box5674_8_gram36_leftRows.map Grid.ofRows
private theorem box5674_8_gram36_left_eq : splitChild? row5674Orientation.signs box5674_8_gram36_run8 0 0 1 9 (43448595549854) false = box5674_8_gram36_left := by decide +kernel

private def box5674_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram36_run8 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5674_8_gram36_right : Option (Grid 12) := box5674_8_gram36_rightRows.map Grid.ofRows
private theorem box5674_8_gram36_right_eq : splitChild? row5674Orientation.signs box5674_8_gram36_run8 0 0 1 9 (43448595549854) true = box5674_8_gram36_right := by decide +kernel

private def box5674_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram36_left.bind (run row5674Orientation.signs 8 0x8041819440319870719682767293439140919261))).map Grid.toRows)
private def box5674_8_gram37_run0 : Option (Grid 12) := box5674_8_gram37_run0Rows.map Grid.ofRows
private theorem box5674_8_gram37_run0_eq : (box5674_8_gram36_left.bind (run row5674Orientation.signs 8 0x8041819440319870719682767293439140919261)) = box5674_8_gram37_run0 := by decide +kernel

private def box5674_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram37_run0.bind (run row5674Orientation.signs 2 0x80418194))).map Grid.toRows)
private def box5674_8_gram37_run8 : Option (Grid 12) := box5674_8_gram37_run8Rows.map Grid.ofRows
private theorem box5674_8_gram37_run8_eq : (box5674_8_gram37_run0.bind (run row5674Orientation.signs 2 0x80418194)) = box5674_8_gram37_run8 := by decide +kernel

private theorem box5674_8_gram37_run : box5674_8_gram36_left.bind (run row5674Orientation.signs 10 0x8041819440319870719682767293439140919261) = box5674_8_gram37_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x8041819440319870719682767293439140919261 box5674_8_gram37_run0_eq (box5674_8_gram37_run8_eq)

private def box5674_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram37_run8 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram37_left : Option (Grid 12) := box5674_8_gram37_leftRows.map Grid.ofRows
private theorem box5674_8_gram37_left_eq : splitChild? row5674Orientation.signs box5674_8_gram37_run8 0 0 3 9 (-148023317075183) false = box5674_8_gram37_left := by decide +kernel

private def box5674_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram37_run8 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram37_right : Option (Grid 12) := box5674_8_gram37_rightRows.map Grid.ofRows
private theorem box5674_8_gram37_right_eq : splitChild? row5674Orientation.signs box5674_8_gram37_run8 0 0 3 9 (-148023317075183) true = box5674_8_gram37_right := by decide +kernel

private def box5674_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram37_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397a097b396a176a6937693a19390634391))).map Grid.toRows)
private def box5674_8_gram38_run0 : Option (Grid 12) := box5674_8_gram38_run0Rows.map Grid.ofRows
private theorem box5674_8_gram38_run0_eq : (box5674_8_gram37_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397a097b396a176a6937693a19390634391)) = box5674_8_gram38_run0 := by decide +kernel

private def box5674_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397))).map Grid.toRows)
private def box5674_8_gram38_run8 : Option (Grid 12) := box5674_8_gram38_run8Rows.map Grid.ofRows
private theorem box5674_8_gram38_run8_eq : (box5674_8_gram38_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397)) = box5674_8_gram38_run8 := by decide +kernel

private def box5674_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291))).map Grid.toRows)
private def box5674_8_gram38_run16 : Option (Grid 12) := box5674_8_gram38_run16Rows.map Grid.ofRows
private theorem box5674_8_gram38_run16_eq : (box5674_8_gram38_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291)) = box5674_8_gram38_run16 := by decide +kernel

private def box5674_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a295))).map Grid.toRows)
private def box5674_8_gram38_run24 : Option (Grid 12) := box5674_8_gram38_run24Rows.map Grid.ofRows
private theorem box5674_8_gram38_run24_eq : (box5674_8_gram38_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a295)) = box5674_8_gram38_run24 := by decide +kernel

private def box5674_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032))).map Grid.toRows)
private def box5674_8_gram38_run32 : Option (Grid 12) := box5674_8_gram38_run32Rows.map Grid.ofRows
private theorem box5674_8_gram38_run32_eq : (box5674_8_gram38_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032)) = box5674_8_gram38_run32 := by decide +kernel

private def box5674_8_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b1849063))).map Grid.toRows)
private def box5674_8_gram38_run40 : Option (Grid 12) := box5674_8_gram38_run40Rows.map Grid.ofRows
private theorem box5674_8_gram38_run40_eq : (box5674_8_gram38_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b1849063)) = box5674_8_gram38_run40 := by decide +kernel

private def box5674_8_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190))).map Grid.toRows)
private def box5674_8_gram38_run48 : Option (Grid 12) := box5674_8_gram38_run48Rows.map Grid.ofRows
private theorem box5674_8_gram38_run48_eq : (box5674_8_gram38_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b184729395a2b291a291926175902190)) = box5674_8_gram38_run48 := by decide +kernel

private def box5674_8_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram38_run48.bind (run row5674Orientation.signs 5 0x3210329721b672a5a295))).map Grid.toRows)
private def box5674_8_gram38_run56 : Option (Grid 12) := box5674_8_gram38_run56Rows.map Grid.ofRows
private theorem box5674_8_gram38_run56_eq : (box5674_8_gram38_run48.bind (run row5674Orientation.signs 5 0x3210329721b672a5a295)) = box5674_8_gram38_run56 := by decide +kernel

private theorem box5674_8_gram38_run : box5674_8_gram37_left.bind (run row5674Orientation.signs 61 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397a097b396a176a6937693a19390634391) = box5674_8_gram38_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397a097b396a176a6937693a19390634391 box5674_8_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 45 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397 box5674_8_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 37 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291 box5674_8_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 29 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a295 box5674_8_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 21 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032 box5674_8_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 13 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b1849063 box5674_8_gram38_run40_eq (run_from_eq row5674Orientation.signs 8 5 0x3210329721b672a5a295b184729395a2b291a291926175902190 box5674_8_gram38_run48_eq (box5674_8_gram38_run56_eq)))))))

def box5674_8_gram38 : Tree 12 := .close 61 0x3210329721b672a5a295b184729395a2b291a291926175902190b43043a9b0a6b396a2958194b184906395a2a492b0625062b932b432a1326032a291429192614290219098703210a2958194a173b2637163804395a26592a291409192613261403121909870a697a397a097b396a176a6937693a19390634391
private theorem box5674_8_gram38_checked : box5674_8_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram38_run (by decide +kernel)

private def box5674_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram37_right.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43282913291926142909870213043104210b3963296b293b93240919031))).map Grid.toRows)
private def box5674_8_gram39_run0 : Option (Grid 12) := box5674_8_gram39_run0Rows.map Grid.ofRows
private theorem box5674_8_gram39_run0_eq : (box5674_8_gram37_right.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b43282913291926142909870213043104210b3963296b293b93240919031)) = box5674_8_gram39_run0 := by decide +kernel

private def box5674_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram39_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b432829132919261429098702130))).map Grid.toRows)
private def box5674_8_gram39_run8 : Option (Grid 12) := box5674_8_gram39_run8Rows.map Grid.ofRows
private theorem box5674_8_gram39_run8_eq : (box5674_8_gram39_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b2438192b432829132919261429098702130)) = box5674_8_gram39_run8 := by decide +kernel

private def box5674_8_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram39_run8.bind (run row5674Orientation.signs 4 0x321021b6b184b243))).map Grid.toRows)
private def box5674_8_gram39_run16 : Option (Grid 12) := box5674_8_gram39_run16Rows.map Grid.ofRows
private theorem box5674_8_gram39_run16_eq : (box5674_8_gram39_run8.bind (run row5674Orientation.signs 4 0x321021b6b184b243)) = box5674_8_gram39_run16 := by decide +kernel

private theorem box5674_8_gram39_run : box5674_8_gram37_right.bind (run row5674Orientation.signs 20 0x321021b6b184b2438192b43282913291926142909870213043104210b3963296b293b93240919031) = box5674_8_gram39_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x321021b6b184b2438192b43282913291926142909870213043104210b3963296b293b93240919031 box5674_8_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x321021b6b184b2438192b432829132919261429098702130 box5674_8_gram39_run8_eq (box5674_8_gram39_run16_eq))

def box5674_8_gram39 : Tree 12 := .close 20 0x321021b6b184b2438192b43282913291926142909870213043104210b3963296b293b93240919031
private theorem box5674_8_gram39_checked : box5674_8_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram39_run (by decide +kernel)

def box5674_8_gram37 : Tree 12 := .split 10 0x8041819440319870719682767293439140919261 3 9 (-148023317075183) box5674_8_gram38 box5674_8_gram39
private theorem box5674_8_gram37_checked : box5674_8_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram37_run box5674_8_gram37_left_eq box5674_8_gram37_right_eq box5674_8_gram38_checked box5674_8_gram39_checked

private def box5674_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391))).map Grid.toRows)
private def box5674_8_gram40_run0 : Option (Grid 12) := box5674_8_gram40_run0Rows.map Grid.ofRows
private theorem box5674_8_gram40_run0_eq : (box5674_8_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391)) = box5674_8_gram40_run0 := by decide +kernel

private theorem box5674_8_gram40_run : box5674_8_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391) = box5674_8_gram40_run0 :=
  box5674_8_gram40_run0_eq

private def box5674_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram40_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram40_left : Option (Grid 12) := box5674_8_gram40_leftRows.map Grid.ofRows
private theorem box5674_8_gram40_left_eq : splitChild? row5674Orientation.signs box5674_8_gram40_run0 0 0 3 9 (-148023317075183) false = box5674_8_gram40_left := by decide +kernel

private def box5674_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram40_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram40_right : Option (Grid 12) := box5674_8_gram40_rightRows.map Grid.ofRows
private theorem box5674_8_gram40_right_eq : splitChild? row5674Orientation.signs box5674_8_gram40_run0 0 0 3 9 (-148023317075183) true = box5674_8_gram40_right := by decide +kernel

private def box5674_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram40_left.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693b2937293a19390638043439140919031))).map Grid.toRows)
private def box5674_8_gram41_run0 : Option (Grid 12) := box5674_8_gram41_run0Rows.map Grid.ofRows
private theorem box5674_8_gram41_run0_eq : (box5674_8_gram40_left.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693b2937293a19390638043439140919031)) = box5674_8_gram41_run0 := by decide +kernel

private def box5674_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run0.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693))).map Grid.toRows)
private def box5674_8_gram41_run8 : Option (Grid 12) := box5674_8_gram41_run8Rows.map Grid.ofRows
private theorem box5674_8_gram41_run8_eq : (box5674_8_gram41_run0.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693)) = box5674_8_gram41_run8 := by decide +kernel

private def box5674_8_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run8.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a291429140913261804142902190))).map Grid.toRows)
private def box5674_8_gram41_run16 : Option (Grid 12) := box5674_8_gram41_run16Rows.map Grid.ofRows
private theorem box5674_8_gram41_run16_eq : (box5674_8_gram41_run8.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a291429140913261804142902190)) = box5674_8_gram41_run16 := by decide +kernel

private def box5674_8_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run16.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b932))).map Grid.toRows)
private def box5674_8_gram41_run24 : Option (Grid 12) := box5674_8_gram41_run24Rows.map Grid.ofRows
private theorem box5674_8_gram41_run24_eq : (box5674_8_gram41_run16.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b932)) = box5674_8_gram41_run24 := by decide +kernel

private def box5674_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run24.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176))).map Grid.toRows)
private def box5674_8_gram41_run32 : Option (Grid 12) := box5674_8_gram41_run32Rows.map Grid.ofRows
private theorem box5674_8_gram41_run32_eq : (box5674_8_gram41_run24.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176)) = box5674_8_gram41_run32 := by decide +kernel

private def box5674_8_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run32.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261))).map Grid.toRows)
private def box5674_8_gram41_run40 : Option (Grid 12) := box5674_8_gram41_run40Rows.map Grid.ofRows
private theorem box5674_8_gram41_run40_eq : (box5674_8_gram41_run32.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261)) = box5674_8_gram41_run40 := by decide +kernel

private def box5674_8_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run40.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2))).map Grid.toRows)
private def box5674_8_gram41_run48 : Option (Grid 12) := box5674_8_gram41_run48Rows.map Grid.ofRows
private theorem box5674_8_gram41_run48_eq : (box5674_8_gram41_run40.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2)) = box5674_8_gram41_run48 := by decide +kernel

private def box5674_8_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run48.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b430))).map Grid.toRows)
private def box5674_8_gram41_run56 : Option (Grid 12) := box5674_8_gram41_run56Rows.map Grid.ofRows
private theorem box5674_8_gram41_run56_eq : (box5674_8_gram41_run48.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b430)) = box5674_8_gram41_run56 := by decide +kernel

private def box5674_8_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run56.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062))).map Grid.toRows)
private def box5674_8_gram41_run64 : Option (Grid 12) := box5674_8_gram41_run64Rows.map Grid.ofRows
private theorem box5674_8_gram41_run64_eq : (box5674_8_gram41_run56.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062)) = box5674_8_gram41_run64 := by decide +kernel

private def box5674_8_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run64.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5))).map Grid.toRows)
private def box5674_8_gram41_run72 : Option (Grid 12) := box5674_8_gram41_run72Rows.map Grid.ofRows
private theorem box5674_8_gram41_run72_eq : (box5674_8_gram41_run64.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5)) = box5674_8_gram41_run72 := by decide +kernel

private def box5674_8_gram41_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run72.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291))).map Grid.toRows)
private def box5674_8_gram41_run80 : Option (Grid 12) := box5674_8_gram41_run80Rows.map Grid.ofRows
private theorem box5674_8_gram41_run80_eq : (box5674_8_gram41_run72.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291)) = box5674_8_gram41_run80 := by decide +kernel

private def box5674_8_gram41_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run80.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184))).map Grid.toRows)
private def box5674_8_gram41_run88 : Option (Grid 12) := box5674_8_gram41_run88Rows.map Grid.ofRows
private theorem box5674_8_gram41_run88_eq : (box5674_8_gram41_run80.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184)) = box5674_8_gram41_run88 := by decide +kernel

private def box5674_8_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run88.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590))).map Grid.toRows)
private def box5674_8_gram41_run96 : Option (Grid 12) := box5674_8_gram41_run96Rows.map Grid.ofRows
private theorem box5674_8_gram41_run96_eq : (box5674_8_gram41_run88.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590)) = box5674_8_gram41_run96 := by decide +kernel

private def box5674_8_gram41_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run96.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b18472939173))).map Grid.toRows)
private def box5674_8_gram41_run104 : Option (Grid 12) := box5674_8_gram41_run104Rows.map Grid.ofRows
private theorem box5674_8_gram41_run104_eq : (box5674_8_gram41_run96.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b231213032103297b39672a5a295b18472939173)) = box5674_8_gram41_run104 := by decide +kernel

private def box5674_8_gram41_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run104.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b2312130))).map Grid.toRows)
private def box5674_8_gram41_run112 : Option (Grid 12) := box5674_8_gram41_run112Rows.map Grid.ofRows
private theorem box5674_8_gram41_run112_eq : (box5674_8_gram41_run104.bind (run row5674Orientation.signs 8 0x917371929372973232b1b2619261b2312130)) = box5674_8_gram41_run112 := by decide +kernel

private def box5674_8_gram41_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram41_run112.bind (run row5674Orientation.signs 1 0x9173))).map Grid.toRows)
private def box5674_8_gram41_run120 : Option (Grid 12) := box5674_8_gram41_run120Rows.map Grid.ofRows
private theorem box5674_8_gram41_run120_eq : (box5674_8_gram41_run112.bind (run row5674Orientation.signs 1 0x9173)) = box5674_8_gram41_run120 := by decide +kernel

private theorem box5674_8_gram41_run : box5674_8_gram40_left.bind (run row5674Orientation.signs 121 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693b2937293a19390638043439140919031) = box5674_8_gram41_run120 :=
  run_from_eq row5674Orientation.signs 8 113 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693b2937293a19390638043439140919031 box5674_8_gram41_run0_eq (run_from_eq row5674Orientation.signs 8 105 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693 box5674_8_gram41_run8_eq (run_from_eq row5674Orientation.signs 8 97 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a291429140913261804142902190 box5674_8_gram41_run16_eq (run_from_eq row5674Orientation.signs 8 89 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b932 box5674_8_gram41_run24_eq (run_from_eq row5674Orientation.signs 8 81 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176 box5674_8_gram41_run32_eq (run_from_eq row5674Orientation.signs 8 73 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261 box5674_8_gram41_run40_eq (run_from_eq row5674Orientation.signs 8 65 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2 box5674_8_gram41_run48_eq (run_from_eq row5674Orientation.signs 8 57 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b430 box5674_8_gram41_run56_eq (run_from_eq row5674Orientation.signs 8 49 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062 box5674_8_gram41_run64_eq (run_from_eq row5674Orientation.signs 8 41 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5 box5674_8_gram41_run72_eq (run_from_eq row5674Orientation.signs 8 33 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291 box5674_8_gram41_run80_eq (run_from_eq row5674Orientation.signs 8 25 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184 box5674_8_gram41_run88_eq (run_from_eq row5674Orientation.signs 8 17 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590 box5674_8_gram41_run96_eq (run_from_eq row5674Orientation.signs 8 9 0x917371929372973232b1b2619261b231213032103297b39672a5a295b18472939173 box5674_8_gram41_run104_eq (run_from_eq row5674Orientation.signs 8 1 0x917371929372973232b1b2619261b2312130 box5674_8_gram41_run112_eq (box5674_8_gram41_run120_eq)))))))))))))))

def box5674_8_gram41 : Tree 12 := .close 121 0x917371929372973232b1b2619261b231213032103297b39672a5a295b1847293917395a281927192b162a2918291b9217590b430213032103297b39672a5a295b184a1b395a2b162b0625062b9326032b291a29175909870b43021303210329772a5a295b184a1b3729395a2b162b0625062b9326032b291a291804175902190b4303210b0a6b396a2958194b184804395a2b0625062b93260324391a29140913261903121909870b4303210b0a6b396a176a295819491737163b24395a2b062b9326032a2914291409132618041429021909870a697a397a097b3968276a1767693b2937293a19390638043439140919031
private theorem box5674_8_gram41_checked : box5674_8_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram41_run (by decide +kernel)

private def box5674_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram40_right.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b39632968276b293a2937293a193b932))).map Grid.toRows)
private def box5674_8_gram42_run0 : Option (Grid 12) := box5674_8_gram42_run0Rows.map Grid.ofRows
private theorem box5674_8_gram42_run0_eq : (box5674_8_gram40_right.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b39632968276b293a2937293a193b932)) = box5674_8_gram42_run0 := by decide +kernel

private def box5674_8_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397))).map Grid.toRows)
private def box5674_8_gram42_run8 : Option (Grid 12) := box5674_8_gram42_run8Rows.map Grid.ofRows
private theorem box5674_8_gram42_run8_eq : (box5674_8_gram42_run0.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397)) = box5674_8_gram42_run8 := by decide +kernel

private def box5674_8_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295))).map Grid.toRows)
private def box5674_8_gram42_run16 : Option (Grid 12) := box5674_8_gram42_run16Rows.map Grid.ofRows
private theorem box5674_8_gram42_run16_eq : (box5674_8_gram42_run8.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295)) = box5674_8_gram42_run16 := by decide +kernel

private def box5674_8_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run16.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_8_gram42_run24 : Option (Grid 12) := box5674_8_gram42_run24Rows.map Grid.ofRows
private theorem box5674_8_gram42_run24_eq : (box5674_8_gram42_run16.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93)) = box5674_8_gram42_run24 := by decide +kernel

private def box5674_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run24.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032))).map Grid.toRows)
private def box5674_8_gram42_run32 : Option (Grid 12) := box5674_8_gram42_run32Rows.map Grid.ofRows
private theorem box5674_8_gram42_run32_eq : (box5674_8_gram42_run24.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032)) = box5674_8_gram42_run32 := by decide +kernel

private def box5674_8_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run32.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3))).map Grid.toRows)
private def box5674_8_gram42_run40 : Option (Grid 12) := box5674_8_gram42_run40Rows.map Grid.ofRows
private theorem box5674_8_gram42_run40_eq : (box5674_8_gram42_run32.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3)) = box5674_8_gram42_run40 := by decide +kernel

private def box5674_8_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run40.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a13260327590))).map Grid.toRows)
private def box5674_8_gram42_run48 : Option (Grid 12) := box5674_8_gram42_run48Rows.map Grid.ofRows
private theorem box5674_8_gram42_run48_eq : (box5674_8_gram42_run40.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a13260327590)) = box5674_8_gram42_run48 := by decide +kernel

private def box5674_8_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run48.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293))).map Grid.toRows)
private def box5674_8_gram42_run56 : Option (Grid 12) := box5674_8_gram42_run56Rows.map Grid.ofRows
private theorem box5674_8_gram42_run56_eq : (box5674_8_gram42_run48.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293)) = box5674_8_gram42_run56 := by decide +kernel

private def box5674_8_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run56.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5))).map Grid.toRows)
private def box5674_8_gram42_run64 : Option (Grid 12) := box5674_8_gram42_run64Rows.map Grid.ofRows
private theorem box5674_8_gram42_run64_eq : (box5674_8_gram42_run56.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5)) = box5674_8_gram42_run64 := by decide +kernel

private def box5674_8_gram42_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run64.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032))).map Grid.toRows)
private def box5674_8_gram42_run72 : Option (Grid 12) := box5674_8_gram42_run72Rows.map Grid.ofRows
private theorem box5674_8_gram42_run72_eq : (box5674_8_gram42_run64.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032)) = box5674_8_gram42_run72 := by decide +kernel

private def box5674_8_gram42_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run72.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba93))).map Grid.toRows)
private def box5674_8_gram42_run80 : Option (Grid 12) := box5674_8_gram42_run80Rows.map Grid.ofRows
private theorem box5674_8_gram42_run80_eq : (box5674_8_gram42_run72.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba93)) = box5674_8_gram42_run80 := by decide +kernel

private def box5674_8_gram42_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run80.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297))).map Grid.toRows)
private def box5674_8_gram42_run88 : Option (Grid 12) := box5674_8_gram42_run88Rows.map Grid.ofRows
private theorem box5674_8_gram42_run88_eq : (box5674_8_gram42_run80.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297)) = box5674_8_gram42_run88 := by decide +kernel

private def box5674_8_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run88.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031))).map Grid.toRows)
private def box5674_8_gram42_run96 : Option (Grid 12) := box5674_8_gram42_run96Rows.map Grid.ofRows
private theorem box5674_8_gram42_run96_eq : (box5674_8_gram42_run88.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031)) = box5674_8_gram42_run96 := by decide +kernel

private def box5674_8_gram42_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run96.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162))).map Grid.toRows)
private def box5674_8_gram42_run104 : Option (Grid 12) := box5674_8_gram42_run104Rows.map Grid.ofRows
private theorem box5674_8_gram42_run104_eq : (box5674_8_gram42_run96.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162)) = box5674_8_gram42_run104 := by decide +kernel

private def box5674_8_gram42_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run104.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184))).map Grid.toRows)
private def box5674_8_gram42_run112 : Option (Grid 12) := box5674_8_gram42_run112Rows.map Grid.ofRows
private theorem box5674_8_gram42_run112_eq : (box5674_8_gram42_run104.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184)) = box5674_8_gram42_run112 := by decide +kernel

private def box5674_8_gram42_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run112.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320))).map Grid.toRows)
private def box5674_8_gram42_run120 : Option (Grid 12) := box5674_8_gram42_run120Rows.map Grid.ofRows
private theorem box5674_8_gram42_run120_eq : (box5674_8_gram42_run112.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320)) = box5674_8_gram42_run120 := by decide +kernel

private def box5674_8_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run120.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b162))).map Grid.toRows)
private def box5674_8_gram42_run128 : Option (Grid 12) := box5674_8_gram42_run128Rows.map Grid.ofRows
private theorem box5674_8_gram42_run128_eq : (box5674_8_gram42_run120.bind (run row5674Orientation.signs 8 0x62b1b26121303210329721b672a5a295b18495b372938192b162)) = box5674_8_gram42_run128 := by decide +kernel

private def box5674_8_gram42_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram42_run128.bind (run row5674Orientation.signs 5 0x62b1b261213032103297))).map Grid.toRows)
private def box5674_8_gram42_run136 : Option (Grid 12) := box5674_8_gram42_run136Rows.map Grid.ofRows
private theorem box5674_8_gram42_run136_eq : (box5674_8_gram42_run128.bind (run row5674Orientation.signs 5 0x62b1b261213032103297)) = box5674_8_gram42_run136 := by decide +kernel

private theorem box5674_8_gram42_run : box5674_8_gram40_right.bind (run row5674Orientation.signs 141 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b39632968276b293a2937293a193b932) = box5674_8_gram42_run136 :=
  run_from_eq row5674Orientation.signs 8 133 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b39632968276b293a2937293a193b932 box5674_8_gram42_run0_eq (run_from_eq row5674Orientation.signs 8 125 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397 box5674_8_gram42_run8_eq (run_from_eq row5674Orientation.signs 8 117 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295 box5674_8_gram42_run16_eq (run_from_eq row5674Orientation.signs 8 109 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93 box5674_8_gram42_run24_eq (run_from_eq row5674Orientation.signs 8 101 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032 box5674_8_gram42_run32_eq (run_from_eq row5674Orientation.signs 8 93 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3 box5674_8_gram42_run40_eq (run_from_eq row5674Orientation.signs 8 85 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a13260327590 box5674_8_gram42_run48_eq (run_from_eq row5674Orientation.signs 8 77 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293 box5674_8_gram42_run56_eq (run_from_eq row5674Orientation.signs 8 69 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5 box5674_8_gram42_run64_eq (run_from_eq row5674Orientation.signs 8 61 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032 box5674_8_gram42_run72_eq (run_from_eq row5674Orientation.signs 8 53 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba93 box5674_8_gram42_run80_eq (run_from_eq row5674Orientation.signs 8 45 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297 box5674_8_gram42_run88_eq (run_from_eq row5674Orientation.signs 8 37 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031 box5674_8_gram42_run96_eq (run_from_eq row5674Orientation.signs 8 29 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162 box5674_8_gram42_run104_eq (run_from_eq row5674Orientation.signs 8 21 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184 box5674_8_gram42_run112_eq (run_from_eq row5674Orientation.signs 8 13 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320 box5674_8_gram42_run120_eq (run_from_eq row5674Orientation.signs 8 5 0x62b1b26121303210329721b672a5a295b18495b372938192b162 box5674_8_gram42_run128_eq (box5674_8_gram42_run136_eq)))))))))))))))))

def box5674_8_gram42 : Tree 12 := .close 141 0x62b1b26121303210329721b672a5a295b18495b372938192b1628291b231b92175909870b43021305320321043a953a73297b39672a5a295b184a2b3b2a3ba937293906395a28192b162b062b9326032a491a29182918041b031403175909870b4302130321043a93297b39672a5a295b184a2b3a1b3b2a3ba937293906395a2b162b062b932a1326032a491b0917590b43021303297b39672a5a2958194b184a2b3a1b3b2a3ba937293906395a2b162b062b932a132603275909870b43021303210b396a2958194a2b3b2a3ba93906395a2b0625062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b39632968276b293a2937293a193b932
private theorem box5674_8_gram42_checked : box5674_8_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram42_run (by decide +kernel)

def box5674_8_gram40 : Tree 12 := .split 4 0x8041403180434391 3 9 (-148023317075183) box5674_8_gram41 box5674_8_gram42
private theorem box5674_8_gram40_checked : box5674_8_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram40_run box5674_8_gram40_left_eq box5674_8_gram40_right_eq box5674_8_gram41_checked box5674_8_gram42_checked

def box5674_8_gram36 : Tree 12 := .split 9 0xa29595a2a2937163a063a697a3977693b263 1 9 (43448595549854) box5674_8_gram37 box5674_8_gram40
private theorem box5674_8_gram36_checked : box5674_8_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram36_run box5674_8_gram36_left_eq box5674_8_gram36_right_eq box5674_8_gram37_checked box5674_8_gram40_checked

def box5674_8_gram28 : Tree 12 := .split 3 0xb3969063b932 7 9 (-137782141837352) box5674_8_gram29 box5674_8_gram36
private theorem box5674_8_gram28_checked : box5674_8_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram28_run box5674_8_gram28_left_eq box5674_8_gram28_right_eq box5674_8_gram29_checked box5674_8_gram36_checked

def box5674_8_gram20 : Tree 12 := .split 0 0x0 3 9 (-167719813483758) box5674_8_gram21 box5674_8_gram28
private theorem box5674_8_gram20_checked : box5674_8_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram20_run box5674_8_gram20_left_eq box5674_8_gram20_right_eq box5674_8_gram21_checked box5674_8_gram28_checked

private theorem box5674_8_gram43_run : box5674_8_gram19_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram19_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram19_right

private def box5674_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram19_right 0 0 3 9 (-157819030913416) false).map Grid.toRows)
private def box5674_8_gram43_left : Option (Grid 12) := box5674_8_gram43_leftRows.map Grid.ofRows
private theorem box5674_8_gram43_left_eq : splitChild? row5674Orientation.signs box5674_8_gram19_right 0 0 3 9 (-157819030913416) false = box5674_8_gram43_left := by decide +kernel

private def box5674_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram19_right 0 0 3 9 (-157819030913416) true).map Grid.toRows)
private def box5674_8_gram43_right : Option (Grid 12) := box5674_8_gram43_rightRows.map Grid.ofRows
private theorem box5674_8_gram43_right_eq : splitChild? row5674Orientation.signs box5674_8_gram19_right 0 0 3 9 (-157819030913416) true = box5674_8_gram43_right := by decide +kernel

private def box5674_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram43_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram44_run0 : Option (Grid 12) := box5674_8_gram44_run0Rows.map Grid.ofRows
private theorem box5674_8_gram44_run0_eq : (box5674_8_gram43_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram44_run0 := by decide +kernel

private theorem box5674_8_gram44_run : box5674_8_gram43_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram44_run0 :=
  box5674_8_gram44_run0_eq

def box5674_8_gram44 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram44_checked : box5674_8_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram44_run (by decide +kernel)

private def box5674_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram43_right.bind (run row5674Orientation.signs 3 0xb29372939063))).map Grid.toRows)
private def box5674_8_gram45_run0 : Option (Grid 12) := box5674_8_gram45_run0Rows.map Grid.ofRows
private theorem box5674_8_gram45_run0_eq : (box5674_8_gram43_right.bind (run row5674Orientation.signs 3 0xb29372939063)) = box5674_8_gram45_run0 := by decide +kernel

private theorem box5674_8_gram45_run : box5674_8_gram43_right.bind (run row5674Orientation.signs 3 0xb29372939063) = box5674_8_gram45_run0 :=
  box5674_8_gram45_run0_eq

private def box5674_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram45_run0 0 0 7 9 (-137782141837352) false).map Grid.toRows)
private def box5674_8_gram45_left : Option (Grid 12) := box5674_8_gram45_leftRows.map Grid.ofRows
private theorem box5674_8_gram45_left_eq : splitChild? row5674Orientation.signs box5674_8_gram45_run0 0 0 7 9 (-137782141837352) false = box5674_8_gram45_left := by decide +kernel

private def box5674_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram45_run0 0 0 7 9 (-137782141837352) true).map Grid.toRows)
private def box5674_8_gram45_right : Option (Grid 12) := box5674_8_gram45_rightRows.map Grid.ofRows
private theorem box5674_8_gram45_right_eq : splitChild? row5674Orientation.signs box5674_8_gram45_run0 0 0 7 9 (-137782141837352) true = box5674_8_gram45_right := by decide +kernel

private def box5674_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram45_left.bind (run row5674Orientation.signs 4 0xa293a39782767693))).map Grid.toRows)
private def box5674_8_gram46_run0 : Option (Grid 12) := box5674_8_gram46_run0Rows.map Grid.ofRows
private theorem box5674_8_gram46_run0_eq : (box5674_8_gram45_left.bind (run row5674Orientation.signs 4 0xa293a39782767693)) = box5674_8_gram46_run0 := by decide +kernel

private theorem box5674_8_gram46_run : box5674_8_gram45_left.bind (run row5674Orientation.signs 4 0xa293a39782767693) = box5674_8_gram46_run0 :=
  box5674_8_gram46_run0_eq

private def box5674_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram46_run0 0 0 1 9 (85883717853380) false).map Grid.toRows)
private def box5674_8_gram46_left : Option (Grid 12) := box5674_8_gram46_leftRows.map Grid.ofRows
private theorem box5674_8_gram46_left_eq : splitChild? row5674Orientation.signs box5674_8_gram46_run0 0 0 1 9 (85883717853380) false = box5674_8_gram46_left := by decide +kernel

private def box5674_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram46_run0 0 0 1 9 (85883717853380) true).map Grid.toRows)
private def box5674_8_gram46_right : Option (Grid 12) := box5674_8_gram46_rightRows.map Grid.ofRows
private theorem box5674_8_gram46_right_eq : splitChild? row5674Orientation.signs box5674_8_gram46_run0 0 0 1 9 (85883717853380) true = box5674_8_gram46_right := by decide +kernel

private def box5674_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram46_left.bind (run row5674Orientation.signs 8 0x95a2b062a2b3b2a3ba9380417490b3968043b932439140919031))).map Grid.toRows)
private def box5674_8_gram47_run0 : Option (Grid 12) := box5674_8_gram47_run0Rows.map Grid.ofRows
private theorem box5674_8_gram47_run0_eq : (box5674_8_gram46_left.bind (run row5674Orientation.signs 8 0x95a2b062a2b3b2a3ba9380417490b3968043b932439140919031)) = box5674_8_gram47_run0 := by decide +kernel

private def box5674_8_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram47_run0.bind (run row5674Orientation.signs 5 0x95a2b062a2b3b2a3ba93))).map Grid.toRows)
private def box5674_8_gram47_run8 : Option (Grid 12) := box5674_8_gram47_run8Rows.map Grid.ofRows
private theorem box5674_8_gram47_run8_eq : (box5674_8_gram47_run0.bind (run row5674Orientation.signs 5 0x95a2b062a2b3b2a3ba93)) = box5674_8_gram47_run8 := by decide +kernel

private theorem box5674_8_gram47_run : box5674_8_gram46_left.bind (run row5674Orientation.signs 13 0x95a2b062a2b3b2a3ba9380417490b3968043b932439140919031) = box5674_8_gram47_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x95a2b062a2b3b2a3ba9380417490b3968043b932439140919031 box5674_8_gram47_run0_eq (box5674_8_gram47_run8_eq)

private def box5674_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram47_run8 0 0 3 9 (-143072925790012) false).map Grid.toRows)
private def box5674_8_gram47_left : Option (Grid 12) := box5674_8_gram47_leftRows.map Grid.ofRows
private theorem box5674_8_gram47_left_eq : splitChild? row5674Orientation.signs box5674_8_gram47_run8 0 0 3 9 (-143072925790012) false = box5674_8_gram47_left := by decide +kernel

private def box5674_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram47_run8 0 0 3 9 (-143072925790012) true).map Grid.toRows)
private def box5674_8_gram47_right : Option (Grid 12) := box5674_8_gram47_rightRows.map Grid.ofRows
private theorem box5674_8_gram47_right_eq : splitChild? row5674Orientation.signs box5674_8_gram47_run8 0 0 3 9 (-143072925790012) true = box5674_8_gram47_right := by decide +kernel

private def box5674_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram47_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram48_run0 : Option (Grid 12) := box5674_8_gram48_run0Rows.map Grid.ofRows
private theorem box5674_8_gram48_run0_eq : (box5674_8_gram47_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram48_run0 := by decide +kernel

private theorem box5674_8_gram48_run : box5674_8_gram47_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram48_run0 :=
  box5674_8_gram48_run0_eq

def box5674_8_gram48 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram48_checked : box5674_8_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram48_run (by decide +kernel)

private def box5674_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram47_right.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9a397b3963296b2a3ba93b7939063b932))).map Grid.toRows)
private def box5674_8_gram49_run0 : Option (Grid 12) := box5674_8_gram49_run0Rows.map Grid.ofRows
private theorem box5674_8_gram49_run0_eq : (box5674_8_gram47_right.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9a397b3963296b2a3ba93b7939063b932)) = box5674_8_gram49_run0 := by decide +kernel

private def box5674_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram49_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9))).map Grid.toRows)
private def box5674_8_gram49_run8 : Option (Grid 12) := box5674_8_gram49_run8Rows.map Grid.ofRows
private theorem box5674_8_gram49_run8_eq : (box5674_8_gram49_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9)) = box5674_8_gram49_run8 := by decide +kernel

private def box5674_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram49_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba93))).map Grid.toRows)
private def box5674_8_gram49_run16 : Option (Grid 12) := box5674_8_gram49_run16Rows.map Grid.ofRows
private theorem box5674_8_gram49_run16_eq : (box5674_8_gram49_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba93)) = box5674_8_gram49_run16 := by decide +kernel

private def box5674_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram49_run16.bind (run row5674Orientation.signs 6 0x92a5a2b3a3b2b3a2ba32b261))).map Grid.toRows)
private def box5674_8_gram49_run24 : Option (Grid 12) := box5674_8_gram49_run24Rows.map Grid.ofRows
private theorem box5674_8_gram49_run24_eq : (box5674_8_gram49_run16.bind (run row5674Orientation.signs 6 0x92a5a2b3a3b2b3a2ba32b261)) = box5674_8_gram49_run24 := by decide +kernel

private theorem box5674_8_gram49_run : box5674_8_gram47_right.bind (run row5674Orientation.signs 30 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9a397b3963296b2a3ba93b7939063b932) = box5674_8_gram49_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9a397b3963296b2a3ba93b7939063b932 box5674_8_gram49_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9 box5674_8_gram49_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba93 box5674_8_gram49_run16_eq (box5674_8_gram49_run24_eq)))

def box5674_8_gram49 : Tree 12 := .close 30 0x92a5a2b3a3b2b3a2ba32b26121303210a295b18495b3a2b3b2a3ba938192b162b93282919870b470213053a9a397b3963296b2a3ba93b7939063b932
private theorem box5674_8_gram49_checked : box5674_8_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram49_run (by decide +kernel)

def box5674_8_gram47 : Tree 12 := .split 13 0x95a2b062a2b3b2a3ba9380417490b3968043b932439140919031 3 9 (-143072925790012) box5674_8_gram48 box5674_8_gram49
private theorem box5674_8_gram47_checked : box5674_8_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram47_run box5674_8_gram47_left_eq box5674_8_gram47_right_eq box5674_8_gram48_checked box5674_8_gram49_checked

private def box5674_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram46_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram50_run0 : Option (Grid 12) := box5674_8_gram50_run0Rows.map Grid.ofRows
private theorem box5674_8_gram50_run0_eq : (box5674_8_gram46_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram50_run0 := by decide +kernel

private theorem box5674_8_gram50_run : box5674_8_gram46_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram50_run0 :=
  box5674_8_gram50_run0_eq

def box5674_8_gram50 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram50_checked : box5674_8_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram50_run (by decide +kernel)

def box5674_8_gram46 : Tree 12 := .split 4 0xa293a39782767693 1 9 (85883717853380) box5674_8_gram47 box5674_8_gram50
private theorem box5674_8_gram46_checked : box5674_8_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram46_run box5674_8_gram46_left_eq box5674_8_gram46_right_eq box5674_8_gram47_checked box5674_8_gram50_checked

private def box5674_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram45_right.bind (run row5674Orientation.signs 4 0xa293a39782767693))).map Grid.toRows)
private def box5674_8_gram51_run0 : Option (Grid 12) := box5674_8_gram51_run0Rows.map Grid.ofRows
private theorem box5674_8_gram51_run0_eq : (box5674_8_gram45_right.bind (run row5674Orientation.signs 4 0xa293a39782767693)) = box5674_8_gram51_run0 := by decide +kernel

private theorem box5674_8_gram51_run : box5674_8_gram45_right.bind (run row5674Orientation.signs 4 0xa293a39782767693) = box5674_8_gram51_run0 :=
  box5674_8_gram51_run0_eq

private def box5674_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram51_run0 0 0 1 9 (80545644622951) false).map Grid.toRows)
private def box5674_8_gram51_left : Option (Grid 12) := box5674_8_gram51_leftRows.map Grid.ofRows
private theorem box5674_8_gram51_left_eq : splitChild? row5674Orientation.signs box5674_8_gram51_run0 0 0 1 9 (80545644622951) false = box5674_8_gram51_left := by decide +kernel

private def box5674_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram51_run0 0 0 1 9 (80545644622951) true).map Grid.toRows)
private def box5674_8_gram51_right : Option (Grid 12) := box5674_8_gram51_rightRows.map Grid.ofRows
private theorem box5674_8_gram51_right_eq : splitChild? row5674Orientation.signs box5674_8_gram51_run0 0 0 1 9 (80545644622951) true = box5674_8_gram51_right := by decide +kernel

private def box5674_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram51_left.bind (run row5674Orientation.signs 7 0x8041a295804395a2439140919031))).map Grid.toRows)
private def box5674_8_gram52_run0 : Option (Grid 12) := box5674_8_gram52_run0Rows.map Grid.ofRows
private theorem box5674_8_gram52_run0_eq : (box5674_8_gram51_left.bind (run row5674Orientation.signs 7 0x8041a295804395a2439140919031)) = box5674_8_gram52_run0 := by decide +kernel

private theorem box5674_8_gram52_run : box5674_8_gram51_left.bind (run row5674Orientation.signs 7 0x8041a295804395a2439140919031) = box5674_8_gram52_run0 :=
  box5674_8_gram52_run0_eq

private def box5674_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram52_run0 0 0 3 9 (-143072925790012) false).map Grid.toRows)
private def box5674_8_gram52_left : Option (Grid 12) := box5674_8_gram52_leftRows.map Grid.ofRows
private theorem box5674_8_gram52_left_eq : splitChild? row5674Orientation.signs box5674_8_gram52_run0 0 0 3 9 (-143072925790012) false = box5674_8_gram52_left := by decide +kernel

private def box5674_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram52_run0 0 0 3 9 (-143072925790012) true).map Grid.toRows)
private def box5674_8_gram52_right : Option (Grid 12) := box5674_8_gram52_rightRows.map Grid.ofRows
private theorem box5674_8_gram52_right_eq : splitChild? row5674Orientation.signs box5674_8_gram52_run0 0 0 3 9 (-143072925790012) true = box5674_8_gram52_right := by decide +kernel

private def box5674_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram52_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram53_run0 : Option (Grid 12) := box5674_8_gram53_run0Rows.map Grid.ofRows
private theorem box5674_8_gram53_run0_eq : (box5674_8_gram52_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram53_run0 := by decide +kernel

private theorem box5674_8_gram53_run : box5674_8_gram52_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram53_run0 :=
  box5674_8_gram53_run0_eq

def box5674_8_gram53 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram53_checked : box5674_8_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram53_run (by decide +kernel)

private def box5674_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram52_right.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a291409198702130a397b3963296b293a1939063b932))).map Grid.toRows)
private def box5674_8_gram54_run0 : Option (Grid 12) := box5674_8_gram54_run0Rows.map Grid.ofRows
private theorem box5674_8_gram54_run0_eq : (box5674_8_gram52_right.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a291409198702130a397b3963296b293a1939063b932)) = box5674_8_gram54_run0 := by decide +kernel

private def box5674_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a29140919870))).map Grid.toRows)
private def box5674_8_gram54_run8 : Option (Grid 12) := box5674_8_gram54_run8Rows.map Grid.ofRows
private theorem box5674_8_gram54_run8_eq : (box5674_8_gram54_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a29140919870)) = box5674_8_gram54_run8 := by decide +kernel

private def box5674_8_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a193))).map Grid.toRows)
private def box5674_8_gram54_run16 : Option (Grid 12) := box5674_8_gram54_run16Rows.map Grid.ofRows
private theorem box5674_8_gram54_run16_eq : (box5674_8_gram54_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a193)) = box5674_8_gram54_run16 := by decide +kernel

private def box5674_8_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b430))).map Grid.toRows)
private def box5674_8_gram54_run24 : Option (Grid 12) := box5674_8_gram54_run24Rows.map Grid.ofRows
private theorem box5674_8_gram54_run24_eq : (box5674_8_gram54_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b430)) = box5674_8_gram54_run24 := by decide +kernel

private def box5674_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192))).map Grid.toRows)
private def box5674_8_gram54_run32 : Option (Grid 12) := box5674_8_gram54_run32Rows.map Grid.ofRows
private theorem box5674_8_gram54_run32_eq : (box5674_8_gram54_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192)) = box5674_8_gram54_run32 := by decide +kernel

private def box5674_8_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b430))).map Grid.toRows)
private def box5674_8_gram54_run40 : Option (Grid 12) := box5674_8_gram54_run40Rows.map Grid.ofRows
private theorem box5674_8_gram54_run40_eq : (box5674_8_gram54_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b430)) = box5674_8_gram54_run40 := by decide +kernel

private def box5674_8_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run40.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3))).map Grid.toRows)
private def box5674_8_gram54_run48 : Option (Grid 12) := box5674_8_gram54_run48Rows.map Grid.ofRows
private theorem box5674_8_gram54_run48_eq : (box5674_8_gram54_run40.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b1302130329772a5b18440b3)) = box5674_8_gram54_run48 := by decide +kernel

private def box5674_8_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram54_run48.bind (run row5674Orientation.signs 3 0xb961b941b921))).map Grid.toRows)
private def box5674_8_gram54_run56 : Option (Grid 12) := box5674_8_gram54_run56Rows.map Grid.ofRows
private theorem box5674_8_gram54_run56_eq : (box5674_8_gram54_run48.bind (run row5674Orientation.signs 3 0xb961b941b921)) = box5674_8_gram54_run56 := by decide +kernel

private theorem box5674_8_gram54_run : box5674_8_gram52_right.bind (run row5674Orientation.signs 59 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a291409198702130a397b3963296b293a1939063b932) = box5674_8_gram54_run56 :=
  run_from_eq row5674Orientation.signs 8 51 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a291409198702130a397b3963296b293a1939063b932 box5674_8_gram54_run0_eq (run_from_eq row5674Orientation.signs 8 43 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a29140919870 box5674_8_gram54_run8_eq (run_from_eq row5674Orientation.signs 8 35 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a193 box5674_8_gram54_run16_eq (run_from_eq row5674Orientation.signs 8 27 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b430 box5674_8_gram54_run24_eq (run_from_eq row5674Orientation.signs 8 19 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192 box5674_8_gram54_run32_eq (run_from_eq row5674Orientation.signs 8 11 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b430 box5674_8_gram54_run40_eq (run_from_eq row5674Orientation.signs 8 3 0xb961b941b921b430b230b1302130329772a5b18440b3 box5674_8_gram54_run48_eq (box5674_8_gram54_run56_eq)))))))

def box5674_8_gram54 : Tree 12 := .close 59 0xb961b941b921b430b230b1302130329772a5b18440b3b0438192b0628291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a28192b162b062b932a291409198702130a397b3963296b293a1939063b932
private theorem box5674_8_gram54_checked : box5674_8_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram54_run (by decide +kernel)

def box5674_8_gram52 : Tree 12 := .split 7 0x8041a295804395a2439140919031 3 9 (-143072925790012) box5674_8_gram53 box5674_8_gram54
private theorem box5674_8_gram52_checked : box5674_8_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram52_run box5674_8_gram52_left_eq box5674_8_gram52_right_eq box5674_8_gram53_checked box5674_8_gram54_checked

private def box5674_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram51_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram55_run0 : Option (Grid 12) := box5674_8_gram55_run0Rows.map Grid.ofRows
private theorem box5674_8_gram55_run0_eq : (box5674_8_gram51_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram55_run0 := by decide +kernel

private theorem box5674_8_gram55_run : box5674_8_gram51_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram55_run0 :=
  box5674_8_gram55_run0_eq

def box5674_8_gram55 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram55_checked : box5674_8_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram55_run (by decide +kernel)

def box5674_8_gram51 : Tree 12 := .split 4 0xa293a39782767693 1 9 (80545644622951) box5674_8_gram52 box5674_8_gram55
private theorem box5674_8_gram51_checked : box5674_8_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram51_run box5674_8_gram51_left_eq box5674_8_gram51_right_eq box5674_8_gram52_checked box5674_8_gram55_checked

def box5674_8_gram45 : Tree 12 := .split 3 0xb29372939063 7 9 (-137782141837352) box5674_8_gram46 box5674_8_gram51
private theorem box5674_8_gram45_checked : box5674_8_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram45_run box5674_8_gram45_left_eq box5674_8_gram45_right_eq box5674_8_gram46_checked box5674_8_gram51_checked

def box5674_8_gram43 : Tree 12 := .split 0 0x0 3 9 (-157819030913416) box5674_8_gram44 box5674_8_gram45
private theorem box5674_8_gram43_checked : box5674_8_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram43_run box5674_8_gram43_left_eq box5674_8_gram43_right_eq box5674_8_gram44_checked box5674_8_gram45_checked

def box5674_8_gram19 : Tree 12 := .split 0 0x0 1 9 (64666156701617) box5674_8_gram20 box5674_8_gram43
theorem box5674_8_gram19_checked : box5674_8_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram19_run box5674_8_gram19_left_eq box5674_8_gram19_right_eq box5674_8_gram20_checked box5674_8_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

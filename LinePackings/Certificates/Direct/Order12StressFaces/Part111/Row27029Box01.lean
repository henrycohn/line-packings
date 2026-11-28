module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27029_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27029_1_start : Option (Grid 12) := box27029_1_startRows.map Grid.ofRows
private theorem box27029_1_start_eq : (some (angleStart row27029Pattern row27029Cuts (204157319045446, 204526754952379))) = box27029_1_start := by decide +kernel

private def box27029_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_start.bind (run row27029Orientation.signs 5 0x5410321050212150b1a8))).map Grid.toRows)
private def box27029_1_gram0_run0 : Option (Grid 12) := box27029_1_gram0_run0Rows.map Grid.ofRows
private theorem box27029_1_gram0_run0_eq : (box27029_1_start.bind (run row27029Orientation.signs 5 0x5410321050212150b1a8)) = box27029_1_gram0_run0 := by decide +kernel

private theorem box27029_1_gram0_run : box27029_1_start.bind (run row27029Orientation.signs 5 0x5410321050212150b1a8) = box27029_1_gram0_run0 :=
  box27029_1_gram0_run0_eq

private def box27029_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram0_run0 0 0 1 11 (117137817942413) false).map Grid.toRows)
private def box27029_1_gram0_left : Option (Grid 12) := box27029_1_gram0_leftRows.map Grid.ofRows
private theorem box27029_1_gram0_left_eq : splitChild? row27029Orientation.signs box27029_1_gram0_run0 0 0 1 11 (117137817942413) false = box27029_1_gram0_left := by decide +kernel

private def box27029_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram0_run0 0 0 1 11 (117137817942413) true).map Grid.toRows)
private def box27029_1_gram0_right : Option (Grid 12) := box27029_1_gram0_rightRows.map Grid.ofRows
private theorem box27029_1_gram0_right_eq : splitChild? row27029Orientation.signs box27029_1_gram0_run0 0 0 1 11 (117137817942413) true = box27029_1_gram0_right := by decide +kernel

private def box27029_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram0_left.bind (run row27029Orientation.signs 1 0xa1b8))).map Grid.toRows)
private def box27029_1_gram1_run0 : Option (Grid 12) := box27029_1_gram1_run0Rows.map Grid.ofRows
private theorem box27029_1_gram1_run0_eq : (box27029_1_gram0_left.bind (run row27029Orientation.signs 1 0xa1b8)) = box27029_1_gram1_run0 := by decide +kernel

private theorem box27029_1_gram1_run : box27029_1_gram0_left.bind (run row27029Orientation.signs 1 0xa1b8) = box27029_1_gram1_run0 :=
  box27029_1_gram1_run0_eq

private def box27029_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram1_run0 0 0 3 11 (-101562356265758) false).map Grid.toRows)
private def box27029_1_gram1_left : Option (Grid 12) := box27029_1_gram1_leftRows.map Grid.ofRows
private theorem box27029_1_gram1_left_eq : splitChild? row27029Orientation.signs box27029_1_gram1_run0 0 0 3 11 (-101562356265758) false = box27029_1_gram1_left := by decide +kernel

private def box27029_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram1_run0 0 0 3 11 (-101562356265758) true).map Grid.toRows)
private def box27029_1_gram1_right : Option (Grid 12) := box27029_1_gram1_rightRows.map Grid.ofRows
private theorem box27029_1_gram1_right_eq : splitChild? row27029Orientation.signs box27029_1_gram1_run0 0 0 3 11 (-101562356265758) true = box27029_1_gram1_right := by decide +kernel

private def box27029_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram1_left.bind (run row27029Orientation.signs 5 0xa051a153a3b8a3b5b483))).map Grid.toRows)
private def box27029_1_gram2_run0 : Option (Grid 12) := box27029_1_gram2_run0Rows.map Grid.ofRows
private theorem box27029_1_gram2_run0_eq : (box27029_1_gram1_left.bind (run row27029Orientation.signs 5 0xa051a153a3b8a3b5b483)) = box27029_1_gram2_run0 := by decide +kernel

private theorem box27029_1_gram2_run : box27029_1_gram1_left.bind (run row27029Orientation.signs 5 0xa051a153a3b8a3b5b483) = box27029_1_gram2_run0 :=
  box27029_1_gram2_run0_eq

private def box27029_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram2_run0 0 0 1 11 (73443349437430) false).map Grid.toRows)
private def box27029_1_gram2_left : Option (Grid 12) := box27029_1_gram2_leftRows.map Grid.ofRows
private theorem box27029_1_gram2_left_eq : splitChild? row27029Orientation.signs box27029_1_gram2_run0 0 0 1 11 (73443349437430) false = box27029_1_gram2_left := by decide +kernel

private def box27029_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram2_run0 0 0 1 11 (73443349437430) true).map Grid.toRows)
private def box27029_1_gram2_right : Option (Grid 12) := box27029_1_gram2_rightRows.map Grid.ofRows
private theorem box27029_1_gram2_right_eq : splitChild? row27029Orientation.signs box27029_1_gram2_run0 0 0 1 11 (73443349437430) true = box27029_1_gram2_right := by decide +kernel

private def box27029_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram2_left.bind (run row27029Orientation.signs 7 0xa041a431a031a1b771b5b781b751))).map Grid.toRows)
private def box27029_1_gram3_run0 : Option (Grid 12) := box27029_1_gram3_run0Rows.map Grid.ofRows
private theorem box27029_1_gram3_run0_eq : (box27029_1_gram2_left.bind (run row27029Orientation.signs 7 0xa041a431a031a1b771b5b781b751)) = box27029_1_gram3_run0 := by decide +kernel

private theorem box27029_1_gram3_run : box27029_1_gram2_left.bind (run row27029Orientation.signs 7 0xa041a431a031a1b771b5b781b751) = box27029_1_gram3_run0 :=
  box27029_1_gram3_run0_eq

def box27029_1_gram3 : Tree 12 := .close 7 0xa041a431a031a1b771b5b781b751
private theorem box27029_1_gram3_checked : box27029_1_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram3_run (by decide +kernel)

private def box27029_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram2_right.bind (run row27029Orientation.signs 9 0xa0b1b041b4a0a153a053b041a3b8b381b031))).map Grid.toRows)
private def box27029_1_gram4_run0 : Option (Grid 12) := box27029_1_gram4_run0Rows.map Grid.ofRows
private theorem box27029_1_gram4_run0_eq : (box27029_1_gram2_right.bind (run row27029Orientation.signs 9 0xa0b1b041b4a0a153a053b041a3b8b381b031)) = box27029_1_gram4_run0 := by decide +kernel

private theorem box27029_1_gram4_run : box27029_1_gram2_right.bind (run row27029Orientation.signs 9 0xa0b1b041b4a0a153a053b041a3b8b381b031) = box27029_1_gram4_run0 :=
  box27029_1_gram4_run0_eq

private def box27029_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram4_run0 0 0 3 11 (-143912993814498) false).map Grid.toRows)
private def box27029_1_gram4_left : Option (Grid 12) := box27029_1_gram4_leftRows.map Grid.ofRows
private theorem box27029_1_gram4_left_eq : splitChild? row27029Orientation.signs box27029_1_gram4_run0 0 0 3 11 (-143912993814498) false = box27029_1_gram4_left := by decide +kernel

private def box27029_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram4_run0 0 0 3 11 (-143912993814498) true).map Grid.toRows)
private def box27029_1_gram4_right : Option (Grid 12) := box27029_1_gram4_rightRows.map Grid.ofRows
private theorem box27029_1_gram4_right_eq : splitChild? row27029Orientation.signs box27029_1_gram4_run0 0 0 3 11 (-143912993814498) true = box27029_1_gram4_right := by decide +kernel

private def box27029_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_1_gram5_run0 : Option (Grid 12) := box27029_1_gram5_run0Rows.map Grid.ofRows
private theorem box27029_1_gram5_run0_eq : (box27029_1_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_1_gram5_run0 := by decide +kernel

private theorem box27029_1_gram5_run : box27029_1_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_1_gram5_run0 :=
  box27029_1_gram5_run0_eq

def box27029_1_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_1_gram5_checked : box27029_1_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram5_run (by decide +kernel)

private def box27029_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram4_right.bind (run row27029Orientation.signs 16 0xa341a143a481a34184b3a153a481b4a0a4b8a3b884b3b043a0b1b041b431b4a0))).map Grid.toRows)
private def box27029_1_gram6_run0 : Option (Grid 12) := box27029_1_gram6_run0Rows.map Grid.ofRows
private theorem box27029_1_gram6_run0_eq : (box27029_1_gram4_right.bind (run row27029Orientation.signs 16 0xa341a143a481a34184b3a153a481b4a0a4b8a3b884b3b043a0b1b041b431b4a0)) = box27029_1_gram6_run0 := by decide +kernel

private theorem box27029_1_gram6_run : box27029_1_gram4_right.bind (run row27029Orientation.signs 16 0xa341a143a481a34184b3a153a481b4a0a4b8a3b884b3b043a0b1b041b431b4a0) = box27029_1_gram6_run0 :=
  box27029_1_gram6_run0_eq

def box27029_1_gram6 : Tree 12 := .close 16 0xa341a143a481a34184b3a153a481b4a0a4b8a3b884b3b043a0b1b041b431b4a0
private theorem box27029_1_gram6_checked : box27029_1_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram6_run (by decide +kernel)

def box27029_1_gram4 : Tree 12 := .split 9 0xa0b1b041b4a0a153a053b041a3b8b381b031 3 11 (-143912993814498) box27029_1_gram5 box27029_1_gram6
private theorem box27029_1_gram4_checked : box27029_1_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram4_run box27029_1_gram4_left_eq box27029_1_gram4_right_eq box27029_1_gram5_checked box27029_1_gram6_checked

def box27029_1_gram2 : Tree 12 := .split 5 0xa051a153a3b8a3b5b483 1 11 (73443349437430) box27029_1_gram3 box27029_1_gram4
private theorem box27029_1_gram2_checked : box27029_1_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram2_run box27029_1_gram2_left_eq box27029_1_gram2_right_eq box27029_1_gram3_checked box27029_1_gram4_checked

private theorem box27029_1_gram7_run : box27029_1_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_1_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_1_gram1_right

private def box27029_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram1_right 0 0 1 11 (73443349437430) false).map Grid.toRows)
private def box27029_1_gram7_left : Option (Grid 12) := box27029_1_gram7_leftRows.map Grid.ofRows
private theorem box27029_1_gram7_left_eq : splitChild? row27029Orientation.signs box27029_1_gram1_right 0 0 1 11 (73443349437430) false = box27029_1_gram7_left := by decide +kernel

private def box27029_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram1_right 0 0 1 11 (73443349437430) true).map Grid.toRows)
private def box27029_1_gram7_right : Option (Grid 12) := box27029_1_gram7_rightRows.map Grid.ofRows
private theorem box27029_1_gram7_right_eq : splitChild? row27029Orientation.signs box27029_1_gram1_right 0 0 1 11 (73443349437430) true = box27029_1_gram7_right := by decide +kernel

private def box27029_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram7_left.bind (run row27029Orientation.signs 27 0x831080bab0a8a8b781b7ba7580a3a053a3b153b1a0b1b381ba71a871b751b051a041502181baa8b7a1b771b521b5ba75b175b781b751))).map Grid.toRows)
private def box27029_1_gram8_run0 : Option (Grid 12) := box27029_1_gram8_run0Rows.map Grid.ofRows
private theorem box27029_1_gram8_run0_eq : (box27029_1_gram7_left.bind (run row27029Orientation.signs 27 0x831080bab0a8a8b781b7ba7580a3a053a3b153b1a0b1b381ba71a871b751b051a041502181baa8b7a1b771b521b5ba75b175b781b751)) = box27029_1_gram8_run0 := by decide +kernel

private theorem box27029_1_gram8_run : box27029_1_gram7_left.bind (run row27029Orientation.signs 27 0x831080bab0a8a8b781b7ba7580a3a053a3b153b1a0b1b381ba71a871b751b051a041502181baa8b7a1b771b521b5ba75b175b781b751) = box27029_1_gram8_run0 :=
  box27029_1_gram8_run0_eq

def box27029_1_gram8 : Tree 12 := .close 27 0x831080bab0a8a8b781b7ba7580a3a053a3b153b1a0b1b381ba71a871b751b051a041502181baa8b7a1b771b521b5ba75b175b781b751
private theorem box27029_1_gram8_checked : box27029_1_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram8_run (by decide +kernel)

private def box27029_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_1_gram9_run0 : Option (Grid 12) := box27029_1_gram9_run0Rows.map Grid.ofRows
private theorem box27029_1_gram9_run0_eq : (box27029_1_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_1_gram9_run0 := by decide +kernel

private theorem box27029_1_gram9_run : box27029_1_gram7_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_1_gram9_run0 :=
  box27029_1_gram9_run0_eq

private def box27029_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram9_run0 0 0 3 11 (-58121545247699) false).map Grid.toRows)
private def box27029_1_gram9_left : Option (Grid 12) := box27029_1_gram9_leftRows.map Grid.ofRows
private theorem box27029_1_gram9_left_eq : splitChild? row27029Orientation.signs box27029_1_gram9_run0 0 0 3 11 (-58121545247699) false = box27029_1_gram9_left := by decide +kernel

private def box27029_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram9_run0 0 0 3 11 (-58121545247699) true).map Grid.toRows)
private def box27029_1_gram9_right : Option (Grid 12) := box27029_1_gram9_rightRows.map Grid.ofRows
private theorem box27029_1_gram9_right_eq : splitChild? row27029Orientation.signs box27029_1_gram9_run0 0 0 3 11 (-58121545247699) true = box27029_1_gram9_right := by decide +kernel

private def box27029_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_1_gram10_run0 : Option (Grid 12) := box27029_1_gram10_run0Rows.map Grid.ofRows
private theorem box27029_1_gram10_run0_eq : (box27029_1_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_1_gram10_run0 := by decide +kernel

private theorem box27029_1_gram10_run : box27029_1_gram9_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_1_gram10_run0 :=
  box27029_1_gram10_run0_eq

private def box27029_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram10_run0 0 0 1 11 (95290583689921) false).map Grid.toRows)
private def box27029_1_gram10_left : Option (Grid 12) := box27029_1_gram10_leftRows.map Grid.ofRows
private theorem box27029_1_gram10_left_eq : splitChild? row27029Orientation.signs box27029_1_gram10_run0 0 0 1 11 (95290583689921) false = box27029_1_gram10_left := by decide +kernel

private def box27029_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram10_run0 0 0 1 11 (95290583689921) true).map Grid.toRows)
private def box27029_1_gram10_right : Option (Grid 12) := box27029_1_gram10_rightRows.map Grid.ofRows
private theorem box27029_1_gram10_right_eq : splitChild? row27029Orientation.signs box27029_1_gram10_run0 0 0 1 11 (95290583689921) true = box27029_1_gram10_right := by decide +kernel

private def box27029_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram10_left.bind (run row27029Orientation.signs 16 0xa310a043a341a041a431a451a341a175a451a051a3b8a1b871b5ba75b781b751))).map Grid.toRows)
private def box27029_1_gram11_run0 : Option (Grid 12) := box27029_1_gram11_run0Rows.map Grid.ofRows
private theorem box27029_1_gram11_run0_eq : (box27029_1_gram10_left.bind (run row27029Orientation.signs 16 0xa310a043a341a041a431a451a341a175a451a051a3b8a1b871b5ba75b781b751)) = box27029_1_gram11_run0 := by decide +kernel

private theorem box27029_1_gram11_run : box27029_1_gram10_left.bind (run row27029Orientation.signs 16 0xa310a043a341a041a431a451a341a175a451a051a3b8a1b871b5ba75b781b751) = box27029_1_gram11_run0 :=
  box27029_1_gram11_run0_eq

def box27029_1_gram11 : Tree 12 := .close 16 0xa310a043a341a041a431a451a341a175a451a051a3b8a1b871b5ba75b781b751
private theorem box27029_1_gram11_checked : box27029_1_gram11.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram11_run (by decide +kernel)

private def box27029_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram10_right.bind (run row27029Orientation.signs 5 0xa051541050b1b051b031))).map Grid.toRows)
private def box27029_1_gram12_run0 : Option (Grid 12) := box27029_1_gram12_run0Rows.map Grid.ofRows
private theorem box27029_1_gram12_run0_eq : (box27029_1_gram10_right.bind (run row27029Orientation.signs 5 0xa051541050b1b051b031)) = box27029_1_gram12_run0 := by decide +kernel

private theorem box27029_1_gram12_run : box27029_1_gram10_right.bind (run row27029Orientation.signs 5 0xa051541050b1b051b031) = box27029_1_gram12_run0 :=
  box27029_1_gram12_run0_eq

private def box27029_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram12_run0 0 0 3 11 (-79841950756729) false).map Grid.toRows)
private def box27029_1_gram12_left : Option (Grid 12) := box27029_1_gram12_leftRows.map Grid.ofRows
private theorem box27029_1_gram12_left_eq : splitChild? row27029Orientation.signs box27029_1_gram12_run0 0 0 3 11 (-79841950756729) false = box27029_1_gram12_left := by decide +kernel

private def box27029_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram12_run0 0 0 3 11 (-79841950756729) true).map Grid.toRows)
private def box27029_1_gram12_right : Option (Grid 12) := box27029_1_gram12_rightRows.map Grid.ofRows
private theorem box27029_1_gram12_right_eq : splitChild? row27029Orientation.signs box27029_1_gram12_run0 0 0 3 11 (-79841950756729) true = box27029_1_gram12_right := by decide +kernel

private def box27029_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram12_left.bind (run row27029Orientation.signs 19 0xa143a341a4b8a3b4a4b384b3a341a4b0b4a0a153a053a0b1a3b8b483b053b04350b1b431b031))).map Grid.toRows)
private def box27029_1_gram13_run0 : Option (Grid 12) := box27029_1_gram13_run0Rows.map Grid.ofRows
private theorem box27029_1_gram13_run0_eq : (box27029_1_gram12_left.bind (run row27029Orientation.signs 19 0xa143a341a4b8a3b4a4b384b3a341a4b0b4a0a153a053a0b1a3b8b483b053b04350b1b431b031)) = box27029_1_gram13_run0 := by decide +kernel

private theorem box27029_1_gram13_run : box27029_1_gram12_left.bind (run row27029Orientation.signs 19 0xa143a341a4b8a3b4a4b384b3a341a4b0b4a0a153a053a0b1a3b8b483b053b04350b1b431b031) = box27029_1_gram13_run0 :=
  box27029_1_gram13_run0_eq

def box27029_1_gram13 : Tree 12 := .close 19 0xa143a341a4b8a3b4a4b384b3a341a4b0b4a0a153a053a0b1a3b8b483b053b04350b1b431b031
private theorem box27029_1_gram13_checked : box27029_1_gram13.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram13_run (by decide +kernel)

private def box27029_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram12_right.bind (run row27029Orientation.signs 5 0x804384b3b451a3b8b431))).map Grid.toRows)
private def box27029_1_gram14_run0 : Option (Grid 12) := box27029_1_gram14_run0Rows.map Grid.ofRows
private theorem box27029_1_gram14_run0_eq : (box27029_1_gram12_right.bind (run row27029Orientation.signs 5 0x804384b3b451a3b8b431)) = box27029_1_gram14_run0 := by decide +kernel

private theorem box27029_1_gram14_run : box27029_1_gram12_right.bind (run row27029Orientation.signs 5 0x804384b3b451a3b8b431) = box27029_1_gram14_run0 :=
  box27029_1_gram14_run0_eq

private def box27029_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram14_run0 0 0 1 11 (106214200816167) false).map Grid.toRows)
private def box27029_1_gram14_left : Option (Grid 12) := box27029_1_gram14_leftRows.map Grid.ofRows
private theorem box27029_1_gram14_left_eq : splitChild? row27029Orientation.signs box27029_1_gram14_run0 0 0 1 11 (106214200816167) false = box27029_1_gram14_left := by decide +kernel

private def box27029_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram14_run0 0 0 1 11 (106214200816167) true).map Grid.toRows)
private def box27029_1_gram14_right : Option (Grid 12) := box27029_1_gram14_rightRows.map Grid.ofRows
private theorem box27029_1_gram14_right_eq : splitChild? row27029Orientation.signs box27029_1_gram14_run0 0 0 1 11 (106214200816167) true = box27029_1_gram14_right := by decide +kernel

private def box27029_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram14_left.bind (run row27029Orientation.signs 32 0x9143935291529532934192b691a5b9a495a491a4a4b354b3b4a3ba53b253a143a341a43121b0a4803250b4105410a3b8a1b8ba75a37584b381b380b3b253a05373b153b1a0b150b1b781b751b451b431b031))).map Grid.toRows)
private def box27029_1_gram15_run0 : Option (Grid 12) := box27029_1_gram15_run0Rows.map Grid.ofRows
private theorem box27029_1_gram15_run0_eq : (box27029_1_gram14_left.bind (run row27029Orientation.signs 32 0x9143935291529532934192b691a5b9a495a491a4a4b354b3b4a3ba53b253a143a341a43121b0a4803250b4105410a3b8a1b8ba75a37584b381b380b3b253a05373b153b1a0b150b1b781b751b451b431b031)) = box27029_1_gram15_run0 := by decide +kernel

private def box27029_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram15_run0.bind (run row27029Orientation.signs 9 0x9143935291529532934192b691a5b9a495a4))).map Grid.toRows)
private def box27029_1_gram15_run32 : Option (Grid 12) := box27029_1_gram15_run32Rows.map Grid.ofRows
private theorem box27029_1_gram15_run32_eq : (box27029_1_gram15_run0.bind (run row27029Orientation.signs 9 0x9143935291529532934192b691a5b9a495a4)) = box27029_1_gram15_run32 := by decide +kernel

private theorem box27029_1_gram15_run : box27029_1_gram14_left.bind (run row27029Orientation.signs 41 0x9143935291529532934192b691a5b9a495a491a4a4b354b3b4a3ba53b253a143a341a43121b0a4803250b4105410a3b8a1b8ba75a37584b381b380b3b253a05373b153b1a0b150b1b781b751b451b431b031) = box27029_1_gram15_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x9143935291529532934192b691a5b9a495a491a4a4b354b3b4a3ba53b253a143a341a43121b0a4803250b4105410a3b8a1b8ba75a37584b381b380b3b253a05373b153b1a0b150b1b781b751b451b431b031 box27029_1_gram15_run0_eq (box27029_1_gram15_run32_eq)

def box27029_1_gram15 : Tree 12 := .close 41 0x9143935291529532934192b691a5b9a495a491a4a4b354b3b4a3ba53b253a143a341a43121b0a4803250b4105410a3b8a1b8ba75a37584b381b380b3b253a05373b153b1a0b150b1b781b751b451b431b031
private theorem box27029_1_gram15_checked : box27029_1_gram15.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram15_run (by decide +kernel)

private def box27029_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram14_right.bind (run row27029Orientation.signs 11 0xb1a5ba43a143a341a4b884b3b431b410b05353b150b1))).map Grid.toRows)
private def box27029_1_gram16_run0 : Option (Grid 12) := box27029_1_gram16_run0Rows.map Grid.ofRows
private theorem box27029_1_gram16_run0_eq : (box27029_1_gram14_right.bind (run row27029Orientation.signs 11 0xb1a5ba43a143a341a4b884b3b431b410b05353b150b1)) = box27029_1_gram16_run0 := by decide +kernel

private theorem box27029_1_gram16_run : box27029_1_gram14_right.bind (run row27029Orientation.signs 11 0xb1a5ba43a143a341a4b884b3b431b410b05353b150b1) = box27029_1_gram16_run0 :=
  box27029_1_gram16_run0_eq

def box27029_1_gram16 : Tree 12 := .close 11 0xb1a5ba43a143a341a4b884b3b431b410b05353b150b1
private theorem box27029_1_gram16_checked : box27029_1_gram16.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram16_run (by decide +kernel)

def box27029_1_gram14 : Tree 12 := .split 5 0x804384b3b451a3b8b431 1 11 (106214200816167) box27029_1_gram15 box27029_1_gram16
private theorem box27029_1_gram14_checked : box27029_1_gram14.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram14_run box27029_1_gram14_left_eq box27029_1_gram14_right_eq box27029_1_gram15_checked box27029_1_gram16_checked

def box27029_1_gram12 : Tree 12 := .split 5 0xa051541050b1b051b031 3 11 (-79841950756729) box27029_1_gram13 box27029_1_gram14
private theorem box27029_1_gram12_checked : box27029_1_gram12.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram12_run box27029_1_gram12_left_eq box27029_1_gram12_right_eq box27029_1_gram13_checked box27029_1_gram14_checked

def box27029_1_gram10 : Tree 12 := .split 1 0xa3b5 1 11 (95290583689921) box27029_1_gram11 box27029_1_gram12
private theorem box27029_1_gram10_checked : box27029_1_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram10_run box27029_1_gram10_left_eq box27029_1_gram10_right_eq box27029_1_gram11_checked box27029_1_gram12_checked

private theorem box27029_1_gram17_run : box27029_1_gram9_right.bind (run row27029Orientation.signs 0 0x0) = box27029_1_gram9_right :=
  run_from_zero row27029Orientation.signs 0 box27029_1_gram9_right

private def box27029_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram9_right 0 0 1 11 (95290583689921) false).map Grid.toRows)
private def box27029_1_gram17_left : Option (Grid 12) := box27029_1_gram17_leftRows.map Grid.ofRows
private theorem box27029_1_gram17_left_eq : splitChild? row27029Orientation.signs box27029_1_gram9_right 0 0 1 11 (95290583689921) false = box27029_1_gram17_left := by decide +kernel

private def box27029_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram9_right 0 0 1 11 (95290583689921) true).map Grid.toRows)
private def box27029_1_gram17_right : Option (Grid 12) := box27029_1_gram17_rightRows.map Grid.ofRows
private theorem box27029_1_gram17_right_eq : splitChild? row27029Orientation.signs box27029_1_gram9_right 0 0 1 11 (95290583689921) true = box27029_1_gram17_right := by decide +kernel

private def box27029_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram17_left.bind (run row27029Orientation.signs 32 0x42b6423164a9a6b3a4512130632054103210a3b132b12180a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031))).map Grid.toRows)
private def box27029_1_gram18_run0 : Option (Grid 12) := box27029_1_gram18_run0Rows.map Grid.ofRows
private theorem box27029_1_gram18_run0_eq : (box27029_1_gram17_left.bind (run row27029Orientation.signs 32 0x42b6423164a9a6b3a4512130632054103210a3b132b12180a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031)) = box27029_1_gram18_run0 := by decide +kernel

private def box27029_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram18_run0.bind (run row27029Orientation.signs 4 0x42b6423164a9a6b3))).map Grid.toRows)
private def box27029_1_gram18_run32 : Option (Grid 12) := box27029_1_gram18_run32Rows.map Grid.ofRows
private theorem box27029_1_gram18_run32_eq : (box27029_1_gram18_run0.bind (run row27029Orientation.signs 4 0x42b6423164a9a6b3)) = box27029_1_gram18_run32 := by decide +kernel

private theorem box27029_1_gram18_run : box27029_1_gram17_left.bind (run row27029Orientation.signs 36 0x42b6423164a9a6b3a4512130632054103210a3b132b12180a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031) = box27029_1_gram18_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0x42b6423164a9a6b3a4512130632054103210a3b132b12180a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031 box27029_1_gram18_run0_eq (box27029_1_gram18_run32_eq)

def box27029_1_gram18 : Tree 12 := .close 36 0x42b6423164a9a6b3a4512130632054103210a3b132b12180a3b7b2a7ba75a1754283804373b18271b751502121b0b210b2a771b563b484b380b3605250b1b781b751b051b431b031
private theorem box27029_1_gram18_checked : box27029_1_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram18_run (by decide +kernel)

private def box27029_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram17_right.bind (run row27029Orientation.signs 6 0x3210215050b1b031b451b051))).map Grid.toRows)
private def box27029_1_gram19_run0 : Option (Grid 12) := box27029_1_gram19_run0Rows.map Grid.ofRows
private theorem box27029_1_gram19_run0_eq : (box27029_1_gram17_right.bind (run row27029Orientation.signs 6 0x3210215050b1b031b451b051)) = box27029_1_gram19_run0 := by decide +kernel

private theorem box27029_1_gram19_run : box27029_1_gram17_right.bind (run row27029Orientation.signs 6 0x3210215050b1b031b451b051) = box27029_1_gram19_run0 :=
  box27029_1_gram19_run0_eq

private def box27029_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram19_run0 0 0 3 11 (-36401139738670) false).map Grid.toRows)
private def box27029_1_gram19_left : Option (Grid 12) := box27029_1_gram19_leftRows.map Grid.ofRows
private theorem box27029_1_gram19_left_eq : splitChild? row27029Orientation.signs box27029_1_gram19_run0 0 0 3 11 (-36401139738670) false = box27029_1_gram19_left := by decide +kernel

private def box27029_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram19_run0 0 0 3 11 (-36401139738670) true).map Grid.toRows)
private def box27029_1_gram19_right : Option (Grid 12) := box27029_1_gram19_rightRows.map Grid.ofRows
private theorem box27029_1_gram19_right_eq : splitChild? row27029Orientation.signs box27029_1_gram19_run0 0 0 3 11 (-36401139738670) true = box27029_1_gram19_right := by decide +kernel

private def box27029_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram19_left.bind (run row27029Orientation.signs 27 0x8271218064a9a4b38271a3412180a17593b4a3b8a3b773b571b54283804373b1b781a381827121b0a4b8a1b884b381b3b253b431b031))).map Grid.toRows)
private def box27029_1_gram20_run0 : Option (Grid 12) := box27029_1_gram20_run0Rows.map Grid.ofRows
private theorem box27029_1_gram20_run0_eq : (box27029_1_gram19_left.bind (run row27029Orientation.signs 27 0x8271218064a9a4b38271a3412180a17593b4a3b8a3b773b571b54283804373b1b781a381827121b0a4b8a1b884b381b3b253b431b031)) = box27029_1_gram20_run0 := by decide +kernel

private theorem box27029_1_gram20_run : box27029_1_gram19_left.bind (run row27029Orientation.signs 27 0x8271218064a9a4b38271a3412180a17593b4a3b8a3b773b571b54283804373b1b781a381827121b0a4b8a1b884b381b3b253b431b031) = box27029_1_gram20_run0 :=
  box27029_1_gram20_run0_eq

private def box27029_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram20_run0 0 0 1 11 (106214200816167) false).map Grid.toRows)
private def box27029_1_gram20_left : Option (Grid 12) := box27029_1_gram20_leftRows.map Grid.ofRows
private theorem box27029_1_gram20_left_eq : splitChild? row27029Orientation.signs box27029_1_gram20_run0 0 0 1 11 (106214200816167) false = box27029_1_gram20_left := by decide +kernel

private def box27029_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram20_run0 0 0 1 11 (106214200816167) true).map Grid.toRows)
private def box27029_1_gram20_right : Option (Grid 12) := box27029_1_gram20_rightRows.map Grid.ofRows
private theorem box27029_1_gram20_right_eq : splitChild? row27029Orientation.signs box27029_1_gram20_run0 0 0 1 11 (106214200816167) true = box27029_1_gram20_right := by decide +kernel

private def box27029_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram20_left.bind (run row27029Orientation.signs 13 0x4321324042a992b6b9a3ba53b253a2539253a3b153b142313210))).map Grid.toRows)
private def box27029_1_gram21_run0 : Option (Grid 12) := box27029_1_gram21_run0Rows.map Grid.ofRows
private theorem box27029_1_gram21_run0_eq : (box27029_1_gram20_left.bind (run row27029Orientation.signs 13 0x4321324042a992b6b9a3ba53b253a2539253a3b153b142313210)) = box27029_1_gram21_run0 := by decide +kernel

private theorem box27029_1_gram21_run : box27029_1_gram20_left.bind (run row27029Orientation.signs 13 0x4321324042a992b6b9a3ba53b253a2539253a3b153b142313210) = box27029_1_gram21_run0 :=
  box27029_1_gram21_run0_eq

def box27029_1_gram21 : Tree 12 := .close 13 0x4321324042a992b6b9a3ba53b253a2539253a3b153b142313210
private theorem box27029_1_gram21_checked : box27029_1_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram21_run (by decide +kernel)

private def box27029_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram20_right.bind (run row27029Orientation.signs 20 0x92b6925495b3b9a3ba5342315421214042b6a3b493b4a4b354b3b253925353b1b431423121803210))).map Grid.toRows)
private def box27029_1_gram22_run0 : Option (Grid 12) := box27029_1_gram22_run0Rows.map Grid.ofRows
private theorem box27029_1_gram22_run0_eq : (box27029_1_gram20_right.bind (run row27029Orientation.signs 20 0x92b6925495b3b9a3ba5342315421214042b6a3b493b4a4b354b3b253925353b1b431423121803210)) = box27029_1_gram22_run0 := by decide +kernel

private theorem box27029_1_gram22_run : box27029_1_gram20_right.bind (run row27029Orientation.signs 20 0x92b6925495b3b9a3ba5342315421214042b6a3b493b4a4b354b3b253925353b1b431423121803210) = box27029_1_gram22_run0 :=
  box27029_1_gram22_run0_eq

def box27029_1_gram22 : Tree 12 := .close 20 0x92b6925495b3b9a3ba5342315421214042b6a3b493b4a4b354b3b253925353b1b431423121803210
private theorem box27029_1_gram22_checked : box27029_1_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram22_run (by decide +kernel)

def box27029_1_gram20 : Tree 12 := .split 27 0x8271218064a9a4b38271a3412180a17593b4a3b8a3b773b571b54283804373b1b781a381827121b0a4b8a1b884b381b3b253b431b031 1 11 (106214200816167) box27029_1_gram21 box27029_1_gram22
private theorem box27029_1_gram20_checked : box27029_1_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram20_run box27029_1_gram20_left_eq box27029_1_gram20_right_eq box27029_1_gram21_checked box27029_1_gram22_checked

private def box27029_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram19_right.bind (run row27029Orientation.signs 32 0x4321324042a992b6b9439352a2514231321095ba92b69253b9432180321095ba93b482b34283b94380432180b210a4b893b484b382b380b3b253b94353b1b431b031))).map Grid.toRows)
private def box27029_1_gram23_run0 : Option (Grid 12) := box27029_1_gram23_run0Rows.map Grid.ofRows
private theorem box27029_1_gram23_run0_eq : (box27029_1_gram19_right.bind (run row27029Orientation.signs 32 0x4321324042a992b6b9439352a2514231321095ba92b69253b9432180321095ba93b482b34283b94380432180b210a4b893b484b382b380b3b253b94353b1b431b031)) = box27029_1_gram23_run0 := by decide +kernel

private def box27029_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram23_run0.bind (run row27029Orientation.signs 1 0x4321))).map Grid.toRows)
private def box27029_1_gram23_run32 : Option (Grid 12) := box27029_1_gram23_run32Rows.map Grid.ofRows
private theorem box27029_1_gram23_run32_eq : (box27029_1_gram23_run0.bind (run row27029Orientation.signs 1 0x4321)) = box27029_1_gram23_run32 := by decide +kernel

private theorem box27029_1_gram23_run : box27029_1_gram19_right.bind (run row27029Orientation.signs 33 0x4321324042a992b6b9439352a2514231321095ba92b69253b9432180321095ba93b482b34283b94380432180b210a4b893b484b382b380b3b253b94353b1b431b031) = box27029_1_gram23_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x4321324042a992b6b9439352a2514231321095ba92b69253b9432180321095ba93b482b34283b94380432180b210a4b893b484b382b380b3b253b94353b1b431b031 box27029_1_gram23_run0_eq (box27029_1_gram23_run32_eq)

def box27029_1_gram23 : Tree 12 := .close 33 0x4321324042a992b6b9439352a2514231321095ba92b69253b9432180321095ba93b482b34283b94380432180b210a4b893b484b382b380b3b253b94353b1b431b031
private theorem box27029_1_gram23_checked : box27029_1_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram23_run (by decide +kernel)

def box27029_1_gram19 : Tree 12 := .split 6 0x3210215050b1b031b451b051 3 11 (-36401139738670) box27029_1_gram20 box27029_1_gram23
private theorem box27029_1_gram19_checked : box27029_1_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram19_run box27029_1_gram19_left_eq box27029_1_gram19_right_eq box27029_1_gram20_checked box27029_1_gram23_checked

def box27029_1_gram17 : Tree 12 := .split 0 0x0 1 11 (95290583689921) box27029_1_gram18 box27029_1_gram19
private theorem box27029_1_gram17_checked : box27029_1_gram17.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram17_run box27029_1_gram17_left_eq box27029_1_gram17_right_eq box27029_1_gram18_checked box27029_1_gram19_checked

def box27029_1_gram9 : Tree 12 := .split 2 0xb451b051 3 11 (-58121545247699) box27029_1_gram10 box27029_1_gram17
private theorem box27029_1_gram9_checked : box27029_1_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram9_run box27029_1_gram9_left_eq box27029_1_gram9_right_eq box27029_1_gram10_checked box27029_1_gram17_checked

def box27029_1_gram7 : Tree 12 := .split 0 0x0 1 11 (73443349437430) box27029_1_gram8 box27029_1_gram9
private theorem box27029_1_gram7_checked : box27029_1_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram7_run box27029_1_gram7_left_eq box27029_1_gram7_right_eq box27029_1_gram8_checked box27029_1_gram9_checked

def box27029_1_gram1 : Tree 12 := .split 1 0xa1b8 3 11 (-101562356265758) box27029_1_gram2 box27029_1_gram7
private theorem box27029_1_gram1_checked : box27029_1_gram1.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram1_run box27029_1_gram1_left_eq box27029_1_gram1_right_eq box27029_1_gram2_checked box27029_1_gram7_checked

private def box27029_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b351))).map Grid.toRows)
private def box27029_1_gram24_run0 : Option (Grid 12) := box27029_1_gram24_run0Rows.map Grid.ofRows
private theorem box27029_1_gram24_run0_eq : (box27029_1_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b351)) = box27029_1_gram24_run0 := by decide +kernel

private theorem box27029_1_gram24_run : box27029_1_gram0_right.bind (run row27029Orientation.signs 2 0x61b5b351) = box27029_1_gram24_run0 :=
  box27029_1_gram24_run0_eq

private def box27029_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram24_run0 0 0 3 11 (-76627195188048) false).map Grid.toRows)
private def box27029_1_gram24_left : Option (Grid 12) := box27029_1_gram24_leftRows.map Grid.ofRows
private theorem box27029_1_gram24_left_eq : splitChild? row27029Orientation.signs box27029_1_gram24_run0 0 0 3 11 (-76627195188048) false = box27029_1_gram24_left := by decide +kernel

private def box27029_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram24_run0 0 0 3 11 (-76627195188048) true).map Grid.toRows)
private def box27029_1_gram24_right : Option (Grid 12) := box27029_1_gram24_rightRows.map Grid.ofRows
private theorem box27029_1_gram24_right_eq : splitChild? row27029Orientation.signs box27029_1_gram24_run0 0 0 3 11 (-76627195188048) true = box27029_1_gram24_right := by decide +kernel

private def box27029_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram24_left.bind (run row27029Orientation.signs 10 0xa4b0a051a153a053b043b051b431a3b8a3b5b483))).map Grid.toRows)
private def box27029_1_gram25_run0 : Option (Grid 12) := box27029_1_gram25_run0Rows.map Grid.ofRows
private theorem box27029_1_gram25_run0_eq : (box27029_1_gram24_left.bind (run row27029Orientation.signs 10 0xa4b0a051a153a053b043b051b431a3b8a3b5b483)) = box27029_1_gram25_run0 := by decide +kernel

private theorem box27029_1_gram25_run : box27029_1_gram24_left.bind (run row27029Orientation.signs 10 0xa4b0a051a153a053b043b051b431a3b8a3b5b483) = box27029_1_gram25_run0 :=
  box27029_1_gram25_run0_eq

private def box27029_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram25_run0 0 0 1 11 (150638826918831) false).map Grid.toRows)
private def box27029_1_gram25_left : Option (Grid 12) := box27029_1_gram25_leftRows.map Grid.ofRows
private theorem box27029_1_gram25_left_eq : splitChild? row27029Orientation.signs box27029_1_gram25_run0 0 0 1 11 (150638826918831) false = box27029_1_gram25_left := by decide +kernel

private def box27029_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram25_run0 0 0 1 11 (150638826918831) true).map Grid.toRows)
private def box27029_1_gram25_right : Option (Grid 12) := box27029_1_gram25_rightRows.map Grid.ofRows
private theorem box27029_1_gram25_right_eq : splitChild? row27029Orientation.signs box27029_1_gram25_run0 0 0 1 11 (150638826918831) true = box27029_1_gram25_right := by decide +kernel

private def box27029_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram25_left.bind (run row27029Orientation.signs 11 0xa210a1b5ba43a143b341a341a4b0b4a0a0b4b431b031))).map Grid.toRows)
private def box27029_1_gram26_run0 : Option (Grid 12) := box27029_1_gram26_run0Rows.map Grid.ofRows
private theorem box27029_1_gram26_run0_eq : (box27029_1_gram25_left.bind (run row27029Orientation.signs 11 0xa210a1b5ba43a143b341a341a4b0b4a0a0b4b431b031)) = box27029_1_gram26_run0 := by decide +kernel

private theorem box27029_1_gram26_run : box27029_1_gram25_left.bind (run row27029Orientation.signs 11 0xa210a1b5ba43a143b341a341a4b0b4a0a0b4b431b031) = box27029_1_gram26_run0 :=
  box27029_1_gram26_run0_eq

def box27029_1_gram26 : Tree 12 := .close 11 0xa210a1b5ba43a143b341a341a4b0b4a0a0b4b431b031
private theorem box27029_1_gram26_checked : box27029_1_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram26_run (by decide +kernel)

private def box27029_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram25_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_1_gram27_run0 : Option (Grid 12) := box27029_1_gram27_run0Rows.map Grid.ofRows
private theorem box27029_1_gram27_run0_eq : (box27029_1_gram25_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_1_gram27_run0 := by decide +kernel

private theorem box27029_1_gram27_run : box27029_1_gram25_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_1_gram27_run0 :=
  box27029_1_gram27_run0_eq

def box27029_1_gram27 : Tree 12 := .close 1 0xb031
private theorem box27029_1_gram27_checked : box27029_1_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram27_run (by decide +kernel)

def box27029_1_gram25 : Tree 12 := .split 10 0xa4b0a051a153a053b043b051b431a3b8a3b5b483 1 11 (150638826918831) box27029_1_gram26 box27029_1_gram27
private theorem box27029_1_gram25_checked : box27029_1_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram25_run box27029_1_gram25_left_eq box27029_1_gram25_right_eq box27029_1_gram26_checked box27029_1_gram27_checked

private theorem box27029_1_gram28_run : box27029_1_gram24_right.bind (run row27029Orientation.signs 0 0x0) = box27029_1_gram24_right :=
  run_from_zero row27029Orientation.signs 0 box27029_1_gram24_right

private def box27029_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram24_right 0 0 1 11 (160832286447396) false).map Grid.toRows)
private def box27029_1_gram28_left : Option (Grid 12) := box27029_1_gram28_leftRows.map Grid.ofRows
private theorem box27029_1_gram28_left_eq : splitChild? row27029Orientation.signs box27029_1_gram24_right 0 0 1 11 (160832286447396) false = box27029_1_gram28_left := by decide +kernel

private def box27029_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram24_right 0 0 1 11 (160832286447396) true).map Grid.toRows)
private def box27029_1_gram28_right : Option (Grid 12) := box27029_1_gram28_rightRows.map Grid.ofRows
private theorem box27029_1_gram28_right_eq : splitChild? row27029Orientation.signs box27029_1_gram24_right 0 0 1 11 (160832286447396) true = box27029_1_gram28_right := by decide +kernel

private def box27029_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_1_gram29_run0 : Option (Grid 12) := box27029_1_gram29_run0Rows.map Grid.ofRows
private theorem box27029_1_gram29_run0_eq : (box27029_1_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_1_gram29_run0 := by decide +kernel

private theorem box27029_1_gram29_run : box27029_1_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_1_gram29_run0 :=
  box27029_1_gram29_run0_eq

private def box27029_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram29_run0 0 0 3 11 (-45653964708844) false).map Grid.toRows)
private def box27029_1_gram29_left : Option (Grid 12) := box27029_1_gram29_leftRows.map Grid.ofRows
private theorem box27029_1_gram29_left_eq : splitChild? row27029Orientation.signs box27029_1_gram29_run0 0 0 3 11 (-45653964708844) false = box27029_1_gram29_left := by decide +kernel

private def box27029_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram29_run0 0 0 3 11 (-45653964708844) true).map Grid.toRows)
private def box27029_1_gram29_right : Option (Grid 12) := box27029_1_gram29_rightRows.map Grid.ofRows
private theorem box27029_1_gram29_right_eq : splitChild? row27029Orientation.signs box27029_1_gram29_run0 0 0 3 11 (-45653964708844) true = box27029_1_gram29_right := by decide +kernel

private def box27029_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_1_gram30_run0 : Option (Grid 12) := box27029_1_gram30_run0Rows.map Grid.ofRows
private theorem box27029_1_gram30_run0_eq : (box27029_1_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_1_gram30_run0 := by decide +kernel

private theorem box27029_1_gram30_run : box27029_1_gram29_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_1_gram30_run0 :=
  box27029_1_gram30_run0_eq

private def box27029_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram30_run0 0 0 1 11 (138985052194904) false).map Grid.toRows)
private def box27029_1_gram30_left : Option (Grid 12) := box27029_1_gram30_leftRows.map Grid.ofRows
private theorem box27029_1_gram30_left_eq : splitChild? row27029Orientation.signs box27029_1_gram30_run0 0 0 1 11 (138985052194904) false = box27029_1_gram30_left := by decide +kernel

private def box27029_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram30_run0 0 0 1 11 (138985052194904) true).map Grid.toRows)
private def box27029_1_gram30_right : Option (Grid 12) := box27029_1_gram30_rightRows.map Grid.ofRows
private theorem box27029_1_gram30_right_eq : splitChild? row27029Orientation.signs box27029_1_gram30_run0 0 0 1 11 (138985052194904) true = box27029_1_gram30_right := by decide +kernel

private def box27029_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram30_left.bind (run row27029Orientation.signs 4 0xa1b5b05350b1b031))).map Grid.toRows)
private def box27029_1_gram31_run0 : Option (Grid 12) := box27029_1_gram31_run0Rows.map Grid.ofRows
private theorem box27029_1_gram31_run0_eq : (box27029_1_gram30_left.bind (run row27029Orientation.signs 4 0xa1b5b05350b1b031)) = box27029_1_gram31_run0 := by decide +kernel

private theorem box27029_1_gram31_run : box27029_1_gram30_left.bind (run row27029Orientation.signs 4 0xa1b5b05350b1b031) = box27029_1_gram31_run0 :=
  box27029_1_gram31_run0_eq

private def box27029_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram31_run0 0 0 3 11 (-61140579948446) false).map Grid.toRows)
private def box27029_1_gram31_left : Option (Grid 12) := box27029_1_gram31_leftRows.map Grid.ofRows
private theorem box27029_1_gram31_left_eq : splitChild? row27029Orientation.signs box27029_1_gram31_run0 0 0 3 11 (-61140579948446) false = box27029_1_gram31_left := by decide +kernel

private def box27029_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram31_run0 0 0 3 11 (-61140579948446) true).map Grid.toRows)
private def box27029_1_gram31_right : Option (Grid 12) := box27029_1_gram31_rightRows.map Grid.ofRows
private theorem box27029_1_gram31_right_eq : splitChild? row27029Orientation.signs box27029_1_gram31_run0 0 0 3 11 (-61140579948446) true = box27029_1_gram31_right := by decide +kernel

private def box27029_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram31_left.bind (run row27029Orientation.signs 19 0xb3a5a3b4a4b3ba43a341a4b3a4b0b4a0a153b053a053b451a0515410a3b8b04350b1b431b031))).map Grid.toRows)
private def box27029_1_gram32_run0 : Option (Grid 12) := box27029_1_gram32_run0Rows.map Grid.ofRows
private theorem box27029_1_gram32_run0_eq : (box27029_1_gram31_left.bind (run row27029Orientation.signs 19 0xb3a5a3b4a4b3ba43a341a4b3a4b0b4a0a153b053a053b451a0515410a3b8b04350b1b431b031)) = box27029_1_gram32_run0 := by decide +kernel

private theorem box27029_1_gram32_run : box27029_1_gram31_left.bind (run row27029Orientation.signs 19 0xb3a5a3b4a4b3ba43a341a4b3a4b0b4a0a153b053a053b451a0515410a3b8b04350b1b431b031) = box27029_1_gram32_run0 :=
  box27029_1_gram32_run0_eq

def box27029_1_gram32 : Tree 12 := .close 19 0xb3a5a3b4a4b3ba43a341a4b3a4b0b4a0a153b053a053b451a0515410a3b8b04350b1b431b031
private theorem box27029_1_gram32_checked : box27029_1_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram32_run (by decide +kernel)

private def box27029_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram31_right.bind (run row27029Orientation.signs 14 0x42314283a34164a9a4b884b382b3b4313250b41050b1b451b031b053))).map Grid.toRows)
private def box27029_1_gram33_run0 : Option (Grid 12) := box27029_1_gram33_run0Rows.map Grid.ofRows
private theorem box27029_1_gram33_run0_eq : (box27029_1_gram31_right.bind (run row27029Orientation.signs 14 0x42314283a34164a9a4b884b382b3b4313250b41050b1b451b031b053)) = box27029_1_gram33_run0 := by decide +kernel

private theorem box27029_1_gram33_run : box27029_1_gram31_right.bind (run row27029Orientation.signs 14 0x42314283a34164a9a4b884b382b3b4313250b41050b1b451b031b053) = box27029_1_gram33_run0 :=
  box27029_1_gram33_run0_eq

private def box27029_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram33_run0 0 0 1 11 (128061435068658) false).map Grid.toRows)
private def box27029_1_gram33_left : Option (Grid 12) := box27029_1_gram33_leftRows.map Grid.ofRows
private theorem box27029_1_gram33_left_eq : splitChild? row27029Orientation.signs box27029_1_gram33_run0 0 0 1 11 (128061435068658) false = box27029_1_gram33_left := by decide +kernel

private def box27029_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram33_run0 0 0 1 11 (128061435068658) true).map Grid.toRows)
private def box27029_1_gram33_right : Option (Grid 12) := box27029_1_gram33_rightRows.map Grid.ofRows
private theorem box27029_1_gram33_right_eq : splitChild? row27029Orientation.signs box27029_1_gram33_run0 0 0 1 11 (128061435068658) true = box27029_1_gram33_right := by decide +kernel

private def box27029_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram33_left.bind (run row27029Orientation.signs 13 0x5042504142505240542042b654b342b3b25354b153b150b1b431))).map Grid.toRows)
private def box27029_1_gram34_run0 : Option (Grid 12) := box27029_1_gram34_run0Rows.map Grid.ofRows
private theorem box27029_1_gram34_run0_eq : (box27029_1_gram33_left.bind (run row27029Orientation.signs 13 0x5042504142505240542042b654b342b3b25354b153b150b1b431)) = box27029_1_gram34_run0 := by decide +kernel

private theorem box27029_1_gram34_run : box27029_1_gram33_left.bind (run row27029Orientation.signs 13 0x5042504142505240542042b654b342b3b25354b153b150b1b431) = box27029_1_gram34_run0 :=
  box27029_1_gram34_run0_eq

def box27029_1_gram34 : Tree 12 := .close 13 0x5042504142505240542042b654b342b3b25354b153b150b1b431
private theorem box27029_1_gram34_checked : box27029_1_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram34_run (by decide +kernel)

private def box27029_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram33_right.bind (run row27029Orientation.signs 7 0xba53ba43a3b8a3b4a4b884b3b431))).map Grid.toRows)
private def box27029_1_gram35_run0 : Option (Grid 12) := box27029_1_gram35_run0Rows.map Grid.ofRows
private theorem box27029_1_gram35_run0_eq : (box27029_1_gram33_right.bind (run row27029Orientation.signs 7 0xba53ba43a3b8a3b4a4b884b3b431)) = box27029_1_gram35_run0 := by decide +kernel

private theorem box27029_1_gram35_run : box27029_1_gram33_right.bind (run row27029Orientation.signs 7 0xba53ba43a3b8a3b4a4b884b3b431) = box27029_1_gram35_run0 :=
  box27029_1_gram35_run0_eq

def box27029_1_gram35 : Tree 12 := .close 7 0xba53ba43a3b8a3b4a4b884b3b431
private theorem box27029_1_gram35_checked : box27029_1_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram35_run (by decide +kernel)

def box27029_1_gram33 : Tree 12 := .split 14 0x42314283a34164a9a4b884b382b3b4313250b41050b1b451b031b053 1 11 (128061435068658) box27029_1_gram34 box27029_1_gram35
private theorem box27029_1_gram33_checked : box27029_1_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram33_run box27029_1_gram33_left_eq box27029_1_gram33_right_eq box27029_1_gram34_checked box27029_1_gram35_checked

def box27029_1_gram31 : Tree 12 := .split 4 0xa1b5b05350b1b031 3 11 (-61140579948446) box27029_1_gram32 box27029_1_gram33
private theorem box27029_1_gram31_checked : box27029_1_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram31_run box27029_1_gram31_left_eq box27029_1_gram31_right_eq box27029_1_gram32_checked box27029_1_gram33_checked

private def box27029_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram30_right.bind (run row27029Orientation.signs 32 0xba53ba43b431b3a8a3b4a4b3b451a341a15354717431a3b8a37274524250a253a3414231a4b8a17584b342838271b45132502150541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_1_gram36_run0 : Option (Grid 12) := box27029_1_gram36_run0Rows.map Grid.ofRows
private theorem box27029_1_gram36_run0_eq : (box27029_1_gram30_right.bind (run row27029Orientation.signs 32 0xba53ba43b431b3a8a3b4a4b3b451a341a15354717431a3b8a37274524250a253a3414231a4b8a17584b342838271b45132502150541073b871b550b1b781b051b431b031)) = box27029_1_gram36_run0 := by decide +kernel

private def box27029_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram36_run0.bind (run row27029Orientation.signs 2 0xba53ba43))).map Grid.toRows)
private def box27029_1_gram36_run32 : Option (Grid 12) := box27029_1_gram36_run32Rows.map Grid.ofRows
private theorem box27029_1_gram36_run32_eq : (box27029_1_gram36_run0.bind (run row27029Orientation.signs 2 0xba53ba43)) = box27029_1_gram36_run32 := by decide +kernel

private theorem box27029_1_gram36_run : box27029_1_gram30_right.bind (run row27029Orientation.signs 34 0xba53ba43b431b3a8a3b4a4b3b451a341a15354717431a3b8a37274524250a253a3414231a4b8a17584b342838271b45132502150541073b871b550b1b781b051b431b031) = box27029_1_gram36_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xba53ba43b431b3a8a3b4a4b3b451a341a15354717431a3b8a37274524250a253a3414231a4b8a17584b342838271b45132502150541073b871b550b1b781b051b431b031 box27029_1_gram36_run0_eq (box27029_1_gram36_run32_eq)

def box27029_1_gram36 : Tree 12 := .close 34 0xba53ba43b431b3a8a3b4a4b3b451a341a15354717431a3b8a37274524250a253a3414231a4b8a17584b342838271b45132502150541073b871b550b1b781b051b431b031
private theorem box27029_1_gram36_checked : box27029_1_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram36_run (by decide +kernel)

def box27029_1_gram30 : Tree 12 := .split 1 0xa3b5 1 11 (138985052194904) box27029_1_gram31 box27029_1_gram36
private theorem box27029_1_gram30_checked : box27029_1_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram30_run box27029_1_gram30_left_eq box27029_1_gram30_right_eq box27029_1_gram31_checked box27029_1_gram36_checked

private theorem box27029_1_gram37_run : box27029_1_gram29_right.bind (run row27029Orientation.signs 0 0x0) = box27029_1_gram29_right :=
  run_from_zero row27029Orientation.signs 0 box27029_1_gram29_right

private def box27029_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram29_right 0 0 1 11 (138985052194904) false).map Grid.toRows)
private def box27029_1_gram37_left : Option (Grid 12) := box27029_1_gram37_leftRows.map Grid.ofRows
private theorem box27029_1_gram37_left_eq : splitChild? row27029Orientation.signs box27029_1_gram29_right 0 0 1 11 (138985052194904) false = box27029_1_gram37_left := by decide +kernel

private def box27029_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram29_right 0 0 1 11 (138985052194904) true).map Grid.toRows)
private def box27029_1_gram37_right : Option (Grid 12) := box27029_1_gram37_rightRows.map Grid.ofRows
private theorem box27029_1_gram37_right_eq : splitChild? row27029Orientation.signs box27029_1_gram29_right 0 0 1 11 (138985052194904) true = box27029_1_gram37_right := by decide +kernel

private def box27029_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram37_left.bind (run row27029Orientation.signs 4 0x4210b430a1b5b031))).map Grid.toRows)
private def box27029_1_gram38_run0 : Option (Grid 12) := box27029_1_gram38_run0Rows.map Grid.ofRows
private theorem box27029_1_gram38_run0_eq : (box27029_1_gram37_left.bind (run row27029Orientation.signs 4 0x4210b430a1b5b031)) = box27029_1_gram38_run0 := by decide +kernel

private theorem box27029_1_gram38_run : box27029_1_gram37_left.bind (run row27029Orientation.signs 4 0x4210b430a1b5b031) = box27029_1_gram38_run0 :=
  box27029_1_gram38_run0_eq

private def box27029_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram38_run0 0 0 3 11 (-30167349469242) false).map Grid.toRows)
private def box27029_1_gram38_left : Option (Grid 12) := box27029_1_gram38_leftRows.map Grid.ofRows
private theorem box27029_1_gram38_left_eq : splitChild? row27029Orientation.signs box27029_1_gram38_run0 0 0 3 11 (-30167349469242) false = box27029_1_gram38_left := by decide +kernel

private def box27029_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram38_run0 0 0 3 11 (-30167349469242) true).map Grid.toRows)
private def box27029_1_gram38_right : Option (Grid 12) := box27029_1_gram38_rightRows.map Grid.ofRows
private theorem box27029_1_gram38_right_eq : splitChild? row27029Orientation.signs box27029_1_gram38_run0 0 0 3 11 (-30167349469242) true = box27029_1_gram38_right := by decide +kernel

private def box27029_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram38_left.bind (run row27029Orientation.signs 30 0x64a9a480a0828271a2512180a17282712180a072a28182712180a081708182712180a0b482b3b25381438043a0513250a4b884b353b150b1b431b031))).map Grid.toRows)
private def box27029_1_gram39_run0 : Option (Grid 12) := box27029_1_gram39_run0Rows.map Grid.ofRows
private theorem box27029_1_gram39_run0_eq : (box27029_1_gram38_left.bind (run row27029Orientation.signs 30 0x64a9a480a0828271a2512180a17282712180a072a28182712180a081708182712180a0b482b3b25381438043a0513250a4b884b353b150b1b431b031)) = box27029_1_gram39_run0 := by decide +kernel

private theorem box27029_1_gram39_run : box27029_1_gram38_left.bind (run row27029Orientation.signs 30 0x64a9a480a0828271a2512180a17282712180a072a28182712180a081708182712180a0b482b3b25381438043a0513250a4b884b353b150b1b431b031) = box27029_1_gram39_run0 :=
  box27029_1_gram39_run0_eq

private def box27029_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram39_run0 0 0 1 11 (128061435068658) false).map Grid.toRows)
private def box27029_1_gram39_left : Option (Grid 12) := box27029_1_gram39_leftRows.map Grid.ofRows
private theorem box27029_1_gram39_left_eq : splitChild? row27029Orientation.signs box27029_1_gram39_run0 0 0 1 11 (128061435068658) false = box27029_1_gram39_left := by decide +kernel

private def box27029_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram39_run0 0 0 1 11 (128061435068658) true).map Grid.toRows)
private def box27029_1_gram39_right : Option (Grid 12) := box27029_1_gram39_rightRows.map Grid.ofRows
private theorem box27029_1_gram39_right_eq : splitChild? row27029Orientation.signs box27029_1_gram39_run0 0 0 1 11 (128061435068658) true = box27029_1_gram39_right := by decide +kernel

private def box27029_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram39_left.bind (run row27029Orientation.signs 11 0x5041542042b654b3b25353b150b1b4314231b0313210))).map Grid.toRows)
private def box27029_1_gram40_run0 : Option (Grid 12) := box27029_1_gram40_run0Rows.map Grid.ofRows
private theorem box27029_1_gram40_run0_eq : (box27029_1_gram39_left.bind (run row27029Orientation.signs 11 0x5041542042b654b3b25353b150b1b4314231b0313210)) = box27029_1_gram40_run0 := by decide +kernel

private theorem box27029_1_gram40_run : box27029_1_gram39_left.bind (run row27029Orientation.signs 11 0x5041542042b654b3b25353b150b1b4314231b0313210) = box27029_1_gram40_run0 :=
  box27029_1_gram40_run0_eq

def box27029_1_gram40 : Tree 12 := .close 11 0x5041542042b654b3b25353b150b1b4314231b0313210
private theorem box27029_1_gram40_checked : box27029_1_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram40_run (by decide +kernel)

private def box27029_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram39_right.bind (run row27029Orientation.signs 13 0x542042b6b2534231325064a9a4b884b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_1_gram41_run0 : Option (Grid 12) := box27029_1_gram41_run0Rows.map Grid.ofRows
private theorem box27029_1_gram41_run0_eq : (box27029_1_gram39_right.bind (run row27029Orientation.signs 13 0x542042b6b2534231325064a9a4b884b354b153b150b1b431b031)) = box27029_1_gram41_run0 := by decide +kernel

private theorem box27029_1_gram41_run : box27029_1_gram39_right.bind (run row27029Orientation.signs 13 0x542042b6b2534231325064a9a4b884b354b153b150b1b431b031) = box27029_1_gram41_run0 :=
  box27029_1_gram41_run0_eq

def box27029_1_gram41 : Tree 12 := .close 13 0x542042b6b2534231325064a9a4b884b354b153b150b1b431b031
private theorem box27029_1_gram41_checked : box27029_1_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram41_run (by decide +kernel)

def box27029_1_gram39 : Tree 12 := .split 30 0x64a9a480a0828271a2512180a17282712180a072a28182712180a081708182712180a0b482b3b25381438043a0513250a4b884b353b150b1b431b031 1 11 (128061435068658) box27029_1_gram40 box27029_1_gram41
private theorem box27029_1_gram39_checked : box27029_1_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram39_run box27029_1_gram39_left_eq box27029_1_gram39_right_eq box27029_1_gram40_checked box27029_1_gram41_checked

private def box27029_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram38_right.bind (run row27029Orientation.signs 32 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b382b321806320321082b3b253a082a07265b160b1a281a0817081827161b032802180321080438271a051218093b463b484b382b380b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_1_gram42_run0 : Option (Grid 12) := box27029_1_gram42_run0Rows.map Grid.ofRows
private theorem box27029_1_gram42_run0_eq : (box27029_1_gram38_right.bind (run row27029Orientation.signs 32 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b382b321806320321082b3b253a082a07265b160b1a281a0817081827161b032802180321080438271a051218093b463b484b382b380b3b25353b150b1b431b031)) = box27029_1_gram42_run0 := by decide +kernel

private def box27029_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram42_run0.bind (run row27029Orientation.signs 19 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b3))).map Grid.toRows)
private def box27029_1_gram42_run32 : Option (Grid 12) := box27029_1_gram42_run32Rows.map Grid.ofRows
private theorem box27029_1_gram42_run32_eq : (box27029_1_gram42_run0.bind (run row27029Orientation.signs 19 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b3)) = box27029_1_gram42_run32 := by decide +kernel

private theorem box27029_1_gram42_run : box27029_1_gram38_right.bind (run row27029Orientation.signs 51 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b382b321806320321082b3b253a082a07265b160b1a281a0817081827161b032802180321080438271a051218093b463b484b382b380b3b25353b150b1b431b031) = box27029_1_gram42_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b382b321806320321082b3b253a082a07265b160b1a281a0817081827161b032802180321080438271a051218093b463b484b382b380b3b25353b150b1b431b031 box27029_1_gram42_run0_eq (box27029_1_gram42_run32_eq)

def box27029_1_gram42 : Tree 12 := .close 51 0xb643b46263524231321064a9a6b84296b26586b365b364b3b25392536352a4802180321065b382b321806320321082b3b253a082a07265b160b1a281a0817081827161b032802180321080438271a051218093b463b484b382b380b3b25353b150b1b431b031
private theorem box27029_1_gram42_checked : box27029_1_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram42_run (by decide +kernel)

def box27029_1_gram38 : Tree 12 := .split 4 0x4210b430a1b5b031 3 11 (-30167349469242) box27029_1_gram39 box27029_1_gram42
private theorem box27029_1_gram38_checked : box27029_1_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram38_run box27029_1_gram38_left_eq box27029_1_gram38_right_eq box27029_1_gram39_checked box27029_1_gram42_checked

private def box27029_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram37_right.bind (run row27029Orientation.signs 12 0xb4513250541063b8a175867171b561b550b1b781b051b031))).map Grid.toRows)
private def box27029_1_gram43_run0 : Option (Grid 12) := box27029_1_gram43_run0Rows.map Grid.ofRows
private theorem box27029_1_gram43_run0_eq : (box27029_1_gram37_right.bind (run row27029Orientation.signs 12 0xb4513250541063b8a175867171b561b550b1b781b051b031)) = box27029_1_gram43_run0 := by decide +kernel

private theorem box27029_1_gram43_run : box27029_1_gram37_right.bind (run row27029Orientation.signs 12 0xb4513250541063b8a175867171b561b550b1b781b051b031) = box27029_1_gram43_run0 :=
  box27029_1_gram43_run0_eq

private def box27029_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram43_run0 0 0 3 11 (-30167349469242) false).map Grid.toRows)
private def box27029_1_gram43_left : Option (Grid 12) := box27029_1_gram43_leftRows.map Grid.ofRows
private theorem box27029_1_gram43_left_eq : splitChild? row27029Orientation.signs box27029_1_gram43_run0 0 0 3 11 (-30167349469242) false = box27029_1_gram43_left := by decide +kernel

private def box27029_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram43_run0 0 0 3 11 (-30167349469242) true).map Grid.toRows)
private def box27029_1_gram43_right : Option (Grid 12) := box27029_1_gram43_rightRows.map Grid.ofRows
private theorem box27029_1_gram43_right_eq : splitChild? row27029Orientation.signs box27029_1_gram43_run0 0 0 3 11 (-30167349469242) true = box27029_1_gram43_right := by decide +kernel

private def box27029_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram43_left.bind (run row27029Orientation.signs 14 0x3250804350b184b3b05350b1b45173b854b3b053b04350b1b431b031))).map Grid.toRows)
private def box27029_1_gram44_run0 : Option (Grid 12) := box27029_1_gram44_run0Rows.map Grid.ofRows
private theorem box27029_1_gram44_run0_eq : (box27029_1_gram43_left.bind (run row27029Orientation.signs 14 0x3250804350b184b3b05350b1b45173b854b3b053b04350b1b431b031)) = box27029_1_gram44_run0 := by decide +kernel

private theorem box27029_1_gram44_run : box27029_1_gram43_left.bind (run row27029Orientation.signs 14 0x3250804350b184b3b05350b1b45173b854b3b053b04350b1b431b031) = box27029_1_gram44_run0 :=
  box27029_1_gram44_run0_eq

private def box27029_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram44_run0 0 0 1 11 (149908669321150) false).map Grid.toRows)
private def box27029_1_gram44_left : Option (Grid 12) := box27029_1_gram44_leftRows.map Grid.ofRows
private theorem box27029_1_gram44_left_eq : splitChild? row27029Orientation.signs box27029_1_gram44_run0 0 0 1 11 (149908669321150) false = box27029_1_gram44_left := by decide +kernel

private def box27029_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram44_run0 0 0 1 11 (149908669321150) true).map Grid.toRows)
private def box27029_1_gram44_right : Option (Grid 12) := box27029_1_gram44_rightRows.map Grid.ofRows
private theorem box27029_1_gram44_right_eq : splitChild? row27029Orientation.signs box27029_1_gram44_run0 0 0 1 11 (149908669321150) true = box27029_1_gram44_right := by decide +kernel

private def box27029_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram44_left.bind (run row27029Orientation.signs 32 0x64a9a496a694a6b364b36352a3b1a3b463b465b36372a17276b165b1a281a34161b02180325064a9a4b873b571b584b382b380b3b25353b160b150b1b431b031))).map Grid.toRows)
private def box27029_1_gram45_run0 : Option (Grid 12) := box27029_1_gram45_run0Rows.map Grid.ofRows
private theorem box27029_1_gram45_run0_eq : (box27029_1_gram44_left.bind (run row27029Orientation.signs 32 0x64a9a496a694a6b364b36352a3b1a3b463b465b36372a17276b165b1a281a34161b02180325064a9a4b873b571b584b382b380b3b25353b160b150b1b431b031)) = box27029_1_gram45_run0 := by decide +kernel

private theorem box27029_1_gram45_run : box27029_1_gram44_left.bind (run row27029Orientation.signs 32 0x64a9a496a694a6b364b36352a3b1a3b463b465b36372a17276b165b1a281a34161b02180325064a9a4b873b571b584b382b380b3b25353b160b150b1b431b031) = box27029_1_gram45_run0 :=
  box27029_1_gram45_run0_eq

def box27029_1_gram45 : Tree 12 := .close 32 0x64a9a496a694a6b364b36352a3b1a3b463b465b36372a17276b165b1a281a34161b02180325064a9a4b873b571b584b382b380b3b25353b160b150b1b431b031
private theorem box27029_1_gram45_checked : box27029_1_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram45_run (by decide +kernel)

private def box27029_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram44_right.bind (run row27029Orientation.signs 20 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b431b031))).map Grid.toRows)
private def box27029_1_gram46_run0 : Option (Grid 12) := box27029_1_gram46_run0Rows.map Grid.ofRows
private theorem box27029_1_gram46_run0_eq : (box27029_1_gram44_right.bind (run row27029Orientation.signs 20 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b431b031)) = box27029_1_gram46_run0 := by decide +kernel

private theorem box27029_1_gram46_run : box27029_1_gram44_right.bind (run row27029Orientation.signs 20 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b431b031) = box27029_1_gram46_run0 :=
  box27029_1_gram46_run0_eq

def box27029_1_gram46 : Tree 12 := .close 20 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b431b031
private theorem box27029_1_gram46_checked : box27029_1_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram46_run (by decide +kernel)

def box27029_1_gram44 : Tree 12 := .split 14 0x3250804350b184b3b05350b1b45173b854b3b053b04350b1b431b031 1 11 (149908669321150) box27029_1_gram45 box27029_1_gram46
private theorem box27029_1_gram44_checked : box27029_1_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram44_run box27029_1_gram44_left_eq box27029_1_gram44_right_eq box27029_1_gram45_checked box27029_1_gram46_checked

private def box27029_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram43_right.bind (run row27029Orientation.signs 32 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180321063b852a7a1752175a3b4a17276b18671a2718271a451218071b58043a082a172a2818271b7212180a3b873b584b354b382b380b3b253b04360b1b431b031))).map Grid.toRows)
private def box27029_1_gram47_run0 : Option (Grid 12) := box27029_1_gram47_run0Rows.map Grid.ofRows
private theorem box27029_1_gram47_run0_eq : (box27029_1_gram43_right.bind (run row27029Orientation.signs 32 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180321063b852a7a1752175a3b4a17276b18671a2718271a451218071b58043a082a172a2818271b7212180a3b873b584b354b382b380b3b253b04360b1b431b031)) = box27029_1_gram47_run0 := by decide +kernel

private def box27029_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram47_run0.bind (run row27029Orientation.signs 27 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180))).map Grid.toRows)
private def box27029_1_gram47_run32 : Option (Grid 12) := box27029_1_gram47_run32Rows.map Grid.ofRows
private theorem box27029_1_gram47_run32_eq : (box27029_1_gram47_run0.bind (run row27029Orientation.signs 27 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180)) = box27029_1_gram47_run32 := by decide +kernel

private theorem box27029_1_gram47_run : box27029_1_gram43_right.bind (run row27029Orientation.signs 59 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180321063b852a7a1752175a3b4a17276b18671a2718271a451218071b58043a082a172a2818271b7212180a3b873b584b354b382b380b3b253b04360b1b431b031) = box27029_1_gram47_run32 :=
  run_from_eq row27029Orientation.signs 32 27 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180321063b852a7a1752175a3b4a17276b18671a2718271a451218071b58043a082a172a2818271b7212180a3b873b584b354b382b380b3b253b04360b1b431b031 box27029_1_gram47_run0_eq (box27029_1_gram47_run32_eq)

def box27029_1_gram47 : Tree 12 := .close 59 0xb36464b3b4636352b4a06320321064a932a852a7a6b365b3a4b3ba53a25365b2a382a08263727352a3b1b281a081a2718271b2512180321063b852a7a1752175a3b4a17276b18671a2718271a451218071b58043a082a172a2818271b7212180a3b873b584b354b382b380b3b253b04360b1b431b031
private theorem box27029_1_gram47_checked : box27029_1_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram47_run (by decide +kernel)

def box27029_1_gram43 : Tree 12 := .split 12 0xb4513250541063b8a175867171b561b550b1b781b051b031 3 11 (-30167349469242) box27029_1_gram44 box27029_1_gram47
private theorem box27029_1_gram43_checked : box27029_1_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram43_run box27029_1_gram43_left_eq box27029_1_gram43_right_eq box27029_1_gram44_checked box27029_1_gram47_checked

def box27029_1_gram37 : Tree 12 := .split 0 0x0 1 11 (138985052194904) box27029_1_gram38 box27029_1_gram43
private theorem box27029_1_gram37_checked : box27029_1_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram37_run box27029_1_gram37_left_eq box27029_1_gram37_right_eq box27029_1_gram38_checked box27029_1_gram43_checked

def box27029_1_gram29 : Tree 12 := .split 2 0xa1b5b051 3 11 (-45653964708844) box27029_1_gram30 box27029_1_gram37
private theorem box27029_1_gram29_checked : box27029_1_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram29_run box27029_1_gram29_left_eq box27029_1_gram29_right_eq box27029_1_gram30_checked box27029_1_gram37_checked

private def box27029_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781))).map Grid.toRows)
private def box27029_1_gram48_run0 : Option (Grid 12) := box27029_1_gram48_run0Rows.map Grid.ofRows
private theorem box27029_1_gram48_run0_eq : (box27029_1_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781)) = box27029_1_gram48_run0 := by decide +kernel

private theorem box27029_1_gram48_run : box27029_1_gram28_right.bind (run row27029Orientation.signs 2 0xb275b781) = box27029_1_gram48_run0 :=
  box27029_1_gram48_run0_eq

private def box27029_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram48_run0 0 0 3 11 (-44590619565682) false).map Grid.toRows)
private def box27029_1_gram48_left : Option (Grid 12) := box27029_1_gram48_leftRows.map Grid.ofRows
private theorem box27029_1_gram48_left_eq : splitChild? row27029Orientation.signs box27029_1_gram48_run0 0 0 3 11 (-44590619565682) false = box27029_1_gram48_left := by decide +kernel

private def box27029_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram48_run0 0 0 3 11 (-44590619565682) true).map Grid.toRows)
private def box27029_1_gram48_right : Option (Grid 12) := box27029_1_gram48_rightRows.map Grid.ofRows
private theorem box27029_1_gram48_right_eq : splitChild? row27029Orientation.signs box27029_1_gram48_run0 0 0 3 11 (-44590619565682) true = box27029_1_gram48_right := by decide +kernel

private def box27029_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram48_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_1_gram49_run0 : Option (Grid 12) := box27029_1_gram49_run0Rows.map Grid.ofRows
private theorem box27029_1_gram49_run0_eq : (box27029_1_gram48_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_1_gram49_run0 := by decide +kernel

private theorem box27029_1_gram49_run : box27029_1_gram48_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_1_gram49_run0 :=
  box27029_1_gram49_run0_eq

def box27029_1_gram49 : Tree 12 := .close 1 0xb031
private theorem box27029_1_gram49_checked : box27029_1_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram49_run (by decide +kernel)

private theorem box27029_1_gram50_run : box27029_1_gram48_right.bind (run row27029Orientation.signs 0 0x0) = box27029_1_gram48_right :=
  run_from_zero row27029Orientation.signs 0 box27029_1_gram48_right

private def box27029_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram48_right 0 0 1 11 (182679520699887) false).map Grid.toRows)
private def box27029_1_gram50_left : Option (Grid 12) := box27029_1_gram50_leftRows.map Grid.ofRows
private theorem box27029_1_gram50_left_eq : splitChild? row27029Orientation.signs box27029_1_gram48_right 0 0 1 11 (182679520699887) false = box27029_1_gram50_left := by decide +kernel

private def box27029_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram48_right 0 0 1 11 (182679520699887) true).map Grid.toRows)
private def box27029_1_gram50_right : Option (Grid 12) := box27029_1_gram50_rightRows.map Grid.ofRows
private theorem box27029_1_gram50_right_eq : splitChild? row27029Orientation.signs box27029_1_gram48_right 0 0 1 11 (182679520699887) true = box27029_1_gram50_right := by decide +kernel

private def box27029_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram50_left.bind (run row27029Orientation.signs 23 0xa0727032867173b5ba75b752b451a0513250a28782b3b25376b150b13250541071b561b5b04350b1b051b431b031))).map Grid.toRows)
private def box27029_1_gram51_run0 : Option (Grid 12) := box27029_1_gram51_run0Rows.map Grid.ofRows
private theorem box27029_1_gram51_run0_eq : (box27029_1_gram50_left.bind (run row27029Orientation.signs 23 0xa0727032867173b5ba75b752b451a0513250a28782b3b25376b150b13250541071b561b5b04350b1b051b431b031)) = box27029_1_gram51_run0 := by decide +kernel

private theorem box27029_1_gram51_run : box27029_1_gram50_left.bind (run row27029Orientation.signs 23 0xa0727032867173b5ba75b752b451a0513250a28782b3b25376b150b13250541071b561b5b04350b1b051b431b031) = box27029_1_gram51_run0 :=
  box27029_1_gram51_run0_eq

private def box27029_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram51_run0 0 0 3 11 (-29635676897661) false).map Grid.toRows)
private def box27029_1_gram51_left : Option (Grid 12) := box27029_1_gram51_leftRows.map Grid.ofRows
private theorem box27029_1_gram51_left_eq : splitChild? row27029Orientation.signs box27029_1_gram51_run0 0 0 3 11 (-29635676897661) false = box27029_1_gram51_left := by decide +kernel

private def box27029_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_1_gram51_run0 0 0 3 11 (-29635676897661) true).map Grid.toRows)
private def box27029_1_gram51_right : Option (Grid 12) := box27029_1_gram51_rightRows.map Grid.ofRows
private theorem box27029_1_gram51_right_eq : splitChild? row27029Orientation.signs box27029_1_gram51_run0 0 0 3 11 (-29635676897661) true = box27029_1_gram51_right := by decide +kernel

private def box27029_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram51_left.bind (run row27029Orientation.signs 21 0x32a832a7a3b4a4b382b3b253a372b451a280a350325073b8ba75a0b454b382b380b3b78350b1b431b031))).map Grid.toRows)
private def box27029_1_gram52_run0 : Option (Grid 12) := box27029_1_gram52_run0Rows.map Grid.ofRows
private theorem box27029_1_gram52_run0_eq : (box27029_1_gram51_left.bind (run row27029Orientation.signs 21 0x32a832a7a3b4a4b382b3b253a372b451a280a350325073b8ba75a0b454b382b380b3b78350b1b431b031)) = box27029_1_gram52_run0 := by decide +kernel

private theorem box27029_1_gram52_run : box27029_1_gram51_left.bind (run row27029Orientation.signs 21 0x32a832a7a3b4a4b382b3b253a372b451a280a350325073b8ba75a0b454b382b380b3b78350b1b431b031) = box27029_1_gram52_run0 :=
  box27029_1_gram52_run0_eq

def box27029_1_gram52 : Tree 12 := .close 21 0x32a832a7a3b4a4b382b3b253a372b451a280a350325073b8ba75a0b454b382b380b3b78350b1b431b031
private theorem box27029_1_gram52_checked : box27029_1_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_1_gram52_run (by decide +kernel)

private def box27029_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram51_right.bind (run row27029Orientation.signs 27 0x82b18271b251213032a821b681b561b5a3b465b3a4b382b365b28572a37263727352b451a3b863b832b8a28785b354b382b3b253b431))).map Grid.toRows)
private def box27029_1_gram53_run0 : Option (Grid 12) := box27029_1_gram53_run0Rows.map Grid.ofRows
private theorem box27029_1_gram53_run0_eq : (box27029_1_gram51_right.bind (run row27029Orientation.signs 27 0x82b18271b251213032a821b681b561b5a3b465b3a4b382b365b28572a37263727352b451a3b863b832b8a28785b354b382b3b253b431)) = box27029_1_gram53_run0 := by decide +kernel

private theorem box27029_1_gram53_run : box27029_1_gram51_right.bind (run row27029Orientation.signs 27 0x82b18271b251213032a821b681b561b5a3b465b3a4b382b365b28572a37263727352b451a3b863b832b8a28785b354b382b3b253b431) = box27029_1_gram53_run0 :=
  box27029_1_gram53_run0_eq

def box27029_1_gram53 : Tree 12 := .close 27 0x82b18271b251213032a821b681b561b5a3b465b3a4b382b365b28572a37263727352b451a3b863b832b8a28785b354b382b3b253b431
private theorem box27029_1_gram53_checked : box27029_1_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram53_run (by decide +kernel)

def box27029_1_gram51 : Tree 12 := .split 23 0xa0727032867173b5ba75b752b451a0513250a28782b3b25376b150b13250541071b561b5b04350b1b051b431b031 3 11 (-29635676897661) box27029_1_gram52 box27029_1_gram53
private theorem box27029_1_gram51_checked : box27029_1_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram50_left = true :=
  Tree.checkToFrom_split_eq box27029_1_gram51_run box27029_1_gram51_left_eq box27029_1_gram51_right_eq box27029_1_gram52_checked box27029_1_gram53_checked

private def box27029_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_1_gram50_right.bind (run row27029Orientation.signs 1 0xb531))).map Grid.toRows)
private def box27029_1_gram54_run0 : Option (Grid 12) := box27029_1_gram54_run0Rows.map Grid.ofRows
private theorem box27029_1_gram54_run0_eq : (box27029_1_gram50_right.bind (run row27029Orientation.signs 1 0xb531)) = box27029_1_gram54_run0 := by decide +kernel

private theorem box27029_1_gram54_run : box27029_1_gram50_right.bind (run row27029Orientation.signs 1 0xb531) = box27029_1_gram54_run0 :=
  box27029_1_gram54_run0_eq

def box27029_1_gram54 : Tree 12 := .close 1 0xb531
private theorem box27029_1_gram54_checked : box27029_1_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box27029_1_gram54_run (by decide +kernel)

def box27029_1_gram50 : Tree 12 := .split 0 0x0 1 11 (182679520699887) box27029_1_gram51 box27029_1_gram54
private theorem box27029_1_gram50_checked : box27029_1_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram50_run box27029_1_gram50_left_eq box27029_1_gram50_right_eq box27029_1_gram51_checked box27029_1_gram54_checked

def box27029_1_gram48 : Tree 12 := .split 2 0xb275b781 3 11 (-44590619565682) box27029_1_gram49 box27029_1_gram50
private theorem box27029_1_gram48_checked : box27029_1_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram48_run box27029_1_gram48_left_eq box27029_1_gram48_right_eq box27029_1_gram49_checked box27029_1_gram50_checked

def box27029_1_gram28 : Tree 12 := .split 0 0x0 1 11 (160832286447396) box27029_1_gram29 box27029_1_gram48
private theorem box27029_1_gram28_checked : box27029_1_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram28_run box27029_1_gram28_left_eq box27029_1_gram28_right_eq box27029_1_gram29_checked box27029_1_gram48_checked

def box27029_1_gram24 : Tree 12 := .split 2 0x61b5b351 3 11 (-76627195188048) box27029_1_gram25 box27029_1_gram28
private theorem box27029_1_gram24_checked : box27029_1_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_1_gram24_run box27029_1_gram24_left_eq box27029_1_gram24_right_eq box27029_1_gram25_checked box27029_1_gram28_checked

def box27029_1_gram0 : Tree 12 := .split 5 0x5410321050212150b1a8 1 11 (117137817942413) box27029_1_gram1 box27029_1_gram24
private theorem box27029_1_gram0_checked : box27029_1_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_1_start = true :=
  Tree.checkToFrom_split_eq box27029_1_gram0_run box27029_1_gram0_left_eq box27029_1_gram0_right_eq box27029_1_gram1_checked box27029_1_gram24_checked

def box27029_1 : CoherenceTree 12 := .box box27029_1_gram0

theorem box27029_1_checked : box27029_1.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27029_1_gram0)
    box27029_1_start_eq box27029_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

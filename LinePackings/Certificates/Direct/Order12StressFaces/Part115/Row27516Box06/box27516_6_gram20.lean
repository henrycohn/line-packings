module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box06.Bounds

/-! # Gram checks for row 27516 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_6_gram20_run : box27516_6_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram0_right

private def box27516_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram0_right 0 0 1 9 (128094201590957) false).map Grid.toRows)
private def box27516_6_gram20_left : Option (Grid 12) := box27516_6_gram20_leftRows.map Grid.ofRows
private theorem box27516_6_gram20_left_eq : splitChild? row27516Orientation.signs box27516_6_gram0_right 0 0 1 9 (128094201590957) false = box27516_6_gram20_left := by decide +kernel

private def box27516_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram0_right 0 0 1 9 (128094201590957) true).map Grid.toRows)
private def box27516_6_gram20_right : Option (Grid 12) := box27516_6_gram20_rightRows.map Grid.ofRows
private theorem box27516_6_gram20_right_eq : splitChild? row27516Orientation.signs box27516_6_gram0_right 0 0 1 9 (128094201590957) true = box27516_6_gram20_right := by decide +kernel

private def box27516_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_6_gram21_run0 : Option (Grid 12) := box27516_6_gram21_run0Rows.map Grid.ofRows
private theorem box27516_6_gram21_run0_eq : (box27516_6_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_6_gram21_run0 := by decide +kernel

private theorem box27516_6_gram21_run : box27516_6_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_6_gram21_run0 :=
  box27516_6_gram21_run0_eq

private def box27516_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_run0 0 0 5 9 (-61986323179888) false).map Grid.toRows)
private def box27516_6_gram21_left : Option (Grid 12) := box27516_6_gram21_leftRows.map Grid.ofRows
private theorem box27516_6_gram21_left_eq : splitChild? row27516Orientation.signs box27516_6_gram21_run0 0 0 5 9 (-61986323179888) false = box27516_6_gram21_left := by decide +kernel

private def box27516_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_run0 0 0 5 9 (-61986323179888) true).map Grid.toRows)
private def box27516_6_gram21_right : Option (Grid 12) := box27516_6_gram21_rightRows.map Grid.ofRows
private theorem box27516_6_gram21_right_eq : splitChild? row27516Orientation.signs box27516_6_gram21_run0 0 0 5 9 (-61986323179888) true = box27516_6_gram21_right := by decide +kernel

private theorem box27516_6_gram22_run : box27516_6_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram21_left

private def box27516_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_left 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27516_6_gram22_left : Option (Grid 12) := box27516_6_gram22_leftRows.map Grid.ofRows
private theorem box27516_6_gram22_left_eq : splitChild? row27516Orientation.signs box27516_6_gram21_left 0 0 1 9 (88954335142914) false = box27516_6_gram22_left := by decide +kernel

private def box27516_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_left 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27516_6_gram22_right : Option (Grid 12) := box27516_6_gram22_rightRows.map Grid.ofRows
private theorem box27516_6_gram22_right_eq : splitChild? row27516Orientation.signs box27516_6_gram21_left 0 0 1 9 (88954335142914) true = box27516_6_gram22_right := by decide +kernel

private def box27516_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram22_left.bind (run row27516Orientation.signs 15 0x609481937062874190314031639460947194918484938193769143919641))).map Grid.toRows)
private def box27516_6_gram23_run0 : Option (Grid 12) := box27516_6_gram23_run0Rows.map Grid.ofRows
private theorem box27516_6_gram23_run0_eq : (box27516_6_gram22_left.bind (run row27516Orientation.signs 15 0x609481937062874190314031639460947194918484938193769143919641)) = box27516_6_gram23_run0 := by decide +kernel

private theorem box27516_6_gram23_run : box27516_6_gram22_left.bind (run row27516Orientation.signs 15 0x609481937062874190314031639460947194918484938193769143919641) = box27516_6_gram23_run0 :=
  box27516_6_gram23_run0_eq

private def box27516_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram23_run0 0 0 5 9 (-82947430726843) false).map Grid.toRows)
private def box27516_6_gram23_left : Option (Grid 12) := box27516_6_gram23_leftRows.map Grid.ofRows
private theorem box27516_6_gram23_left_eq : splitChild? row27516Orientation.signs box27516_6_gram23_run0 0 0 5 9 (-82947430726843) false = box27516_6_gram23_left := by decide +kernel

private def box27516_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram23_run0 0 0 5 9 (-82947430726843) true).map Grid.toRows)
private def box27516_6_gram23_right : Option (Grid 12) := box27516_6_gram23_rightRows.map Grid.ofRows
private theorem box27516_6_gram23_right_eq : splitChild? row27516Orientation.signs box27516_6_gram23_run0 0 0 5 9 (-82947430726843) true = box27516_6_gram23_right := by decide +kernel

private def box27516_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_6_gram24_run0 : Option (Grid 12) := box27516_6_gram24_run0Rows.map Grid.ofRows
private theorem box27516_6_gram24_run0_eq : (box27516_6_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_6_gram24_run0 := by decide +kernel

private theorem box27516_6_gram24_run : box27516_6_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_6_gram24_run0 :=
  box27516_6_gram24_run0_eq

private def box27516_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram24_run0 0 0 1 9 (69891095525592) false).map Grid.toRows)
private def box27516_6_gram24_left : Option (Grid 12) := box27516_6_gram24_leftRows.map Grid.ofRows
private theorem box27516_6_gram24_left_eq : splitChild? row27516Orientation.signs box27516_6_gram24_run0 0 0 1 9 (69891095525592) false = box27516_6_gram24_left := by decide +kernel

private def box27516_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram24_run0 0 0 1 9 (69891095525592) true).map Grid.toRows)
private def box27516_6_gram24_right : Option (Grid 12) := box27516_6_gram24_rightRows.map Grid.ofRows
private theorem box27516_6_gram24_right_eq : splitChild? row27516Orientation.signs box27516_6_gram24_run0 0 0 1 9 (69891095525592) true = box27516_6_gram24_right := by decide +kernel

private def box27516_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram24_left.bind (run row27516Orientation.signs 21 0x7640762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190))).map Grid.toRows)
private def box27516_6_gram25_run0 : Option (Grid 12) := box27516_6_gram25_run0Rows.map Grid.ofRows
private theorem box27516_6_gram25_run0_eq : (box27516_6_gram24_left.bind (run row27516Orientation.signs 21 0x7640762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190)) = box27516_6_gram25_run0 := by decide +kernel

private theorem box27516_6_gram25_run : box27516_6_gram24_left.bind (run row27516Orientation.signs 21 0x7640762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190) = box27516_6_gram25_run0 :=
  box27516_6_gram25_run0_eq

def box27516_6_gram25 : Tree 12 := .close 21 0x7640762070a8a095a985609485938093a0837062769185915391a0918091509140918741964190417190
private theorem box27516_6_gram25_checked : box27516_6_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram25_run (by decide +kernel)

private def box27516_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram24_right.bind (run row27516Orientation.signs 16 0x87a587417590719075a870627691859150918741503171908593819353919031))).map Grid.toRows)
private def box27516_6_gram26_run0 : Option (Grid 12) := box27516_6_gram26_run0Rows.map Grid.ofRows
private theorem box27516_6_gram26_run0_eq : (box27516_6_gram24_right.bind (run row27516Orientation.signs 16 0x87a587417590719075a870627691859150918741503171908593819353919031)) = box27516_6_gram26_run0 := by decide +kernel

private theorem box27516_6_gram26_run : box27516_6_gram24_right.bind (run row27516Orientation.signs 16 0x87a587417590719075a870627691859150918741503171908593819353919031) = box27516_6_gram26_run0 :=
  box27516_6_gram26_run0_eq

def box27516_6_gram26 : Tree 12 := .close 16 0x87a587417590719075a870627691859150918741503171908593819353919031
private theorem box27516_6_gram26_checked : box27516_6_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram26_run (by decide +kernel)

def box27516_6_gram24 : Tree 12 := .split 1 0x8593 1 9 (69891095525592) box27516_6_gram25 box27516_6_gram26
private theorem box27516_6_gram24_checked : box27516_6_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram24_run box27516_6_gram24_left_eq box27516_6_gram24_right_eq box27516_6_gram25_checked box27516_6_gram26_checked

private def box27516_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_6_gram27_run0 : Option (Grid 12) := box27516_6_gram27_run0Rows.map Grid.ofRows
private theorem box27516_6_gram27_run0_eq : (box27516_6_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_6_gram27_run0 := by decide +kernel

private theorem box27516_6_gram27_run : box27516_6_gram23_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_6_gram27_run0 :=
  box27516_6_gram27_run0_eq

private def box27516_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram27_run0 0 0 1 9 (69891095525592) false).map Grid.toRows)
private def box27516_6_gram27_left : Option (Grid 12) := box27516_6_gram27_leftRows.map Grid.ofRows
private theorem box27516_6_gram27_left_eq : splitChild? row27516Orientation.signs box27516_6_gram27_run0 0 0 1 9 (69891095525592) false = box27516_6_gram27_left := by decide +kernel

private def box27516_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram27_run0 0 0 1 9 (69891095525592) true).map Grid.toRows)
private def box27516_6_gram27_right : Option (Grid 12) := box27516_6_gram27_rightRows.map Grid.ofRows
private theorem box27516_6_gram27_right_eq : splitChild? row27516Orientation.signs box27516_6_gram27_run0 0 0 1 9 (69891095525592) true = box27516_6_gram27_right := by decide +kernel

private def box27516_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram27_left.bind (run row27516Orientation.signs 18 0x106560949684865465b38493549354638691859165916391539143915091409196419041))).map Grid.toRows)
private def box27516_6_gram28_run0 : Option (Grid 12) := box27516_6_gram28_run0Rows.map Grid.ofRows
private theorem box27516_6_gram28_run0_eq : (box27516_6_gram27_left.bind (run row27516Orientation.signs 18 0x106560949684865465b38493549354638691859165916391539143915091409196419041)) = box27516_6_gram28_run0 := by decide +kernel

private theorem box27516_6_gram28_run : box27516_6_gram27_left.bind (run row27516Orientation.signs 18 0x106560949684865465b38493549354638691859165916391539143915091409196419041) = box27516_6_gram28_run0 :=
  box27516_6_gram28_run0_eq

def box27516_6_gram28 : Tree 12 := .close 18 0x106560949684865465b38493549354638691859165916391539143915091409196419041
private theorem box27516_6_gram28_checked : box27516_6_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram28_run (by decide +kernel)

private def box27516_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram27_right.bind (run row27516Orientation.signs 13 0x87a58741854175905490719075a8859381937062539150919031))).map Grid.toRows)
private def box27516_6_gram29_run0 : Option (Grid 12) := box27516_6_gram29_run0Rows.map Grid.ofRows
private theorem box27516_6_gram29_run0_eq : (box27516_6_gram27_right.bind (run row27516Orientation.signs 13 0x87a58741854175905490719075a8859381937062539150919031)) = box27516_6_gram29_run0 := by decide +kernel

private theorem box27516_6_gram29_run : box27516_6_gram27_right.bind (run row27516Orientation.signs 13 0x87a58741854175905490719075a8859381937062539150919031) = box27516_6_gram29_run0 :=
  box27516_6_gram29_run0_eq

def box27516_6_gram29 : Tree 12 := .close 13 0x87a58741854175905490719075a8859381937062539150919031
private theorem box27516_6_gram29_checked : box27516_6_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram29_run (by decide +kernel)

def box27516_6_gram27 : Tree 12 := .split 3 0x86b9b8958593 1 9 (69891095525592) box27516_6_gram28 box27516_6_gram29
private theorem box27516_6_gram27_checked : box27516_6_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram27_run box27516_6_gram27_left_eq box27516_6_gram27_right_eq box27516_6_gram28_checked box27516_6_gram29_checked

def box27516_6_gram23 : Tree 12 := .split 15 0x609481937062874190314031639460947194918484938193769143919641 5 9 (-82947430726843) box27516_6_gram24 box27516_6_gram27
private theorem box27516_6_gram23_checked : box27516_6_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram23_run box27516_6_gram23_left_eq box27516_6_gram23_right_eq box27516_6_gram24_checked box27516_6_gram27_checked

private def box27516_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram22_right.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_6_gram30_run0 : Option (Grid 12) := box27516_6_gram30_run0Rows.map Grid.ofRows
private theorem box27516_6_gram30_run0_eq : (box27516_6_gram22_right.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_6_gram30_run0 := by decide +kernel

private theorem box27516_6_gram30_run : box27516_6_gram22_right.bind (run row27516Orientation.signs 2 0x40314391) = box27516_6_gram30_run0 :=
  box27516_6_gram30_run0_eq

private def box27516_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_run0 0 0 5 9 (-82947430726843) false).map Grid.toRows)
private def box27516_6_gram30_left : Option (Grid 12) := box27516_6_gram30_leftRows.map Grid.ofRows
private theorem box27516_6_gram30_left_eq : splitChild? row27516Orientation.signs box27516_6_gram30_run0 0 0 5 9 (-82947430726843) false = box27516_6_gram30_left := by decide +kernel

private def box27516_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_run0 0 0 5 9 (-82947430726843) true).map Grid.toRows)
private def box27516_6_gram30_right : Option (Grid 12) := box27516_6_gram30_rightRows.map Grid.ofRows
private theorem box27516_6_gram30_right_eq : splitChild? row27516Orientation.signs box27516_6_gram30_run0 0 0 5 9 (-82947430726843) true = box27516_6_gram30_right := by decide +kernel

private theorem box27516_6_gram31_run : box27516_6_gram30_left.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram30_left :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram30_left

private def box27516_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_left 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27516_6_gram31_left : Option (Grid 12) := box27516_6_gram31_leftRows.map Grid.ofRows
private theorem box27516_6_gram31_left_eq : splitChild? row27516Orientation.signs box27516_6_gram30_left 0 0 1 9 (108524268366935) false = box27516_6_gram31_left := by decide +kernel

private def box27516_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_left 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27516_6_gram31_right : Option (Grid 12) := box27516_6_gram31_rightRows.map Grid.ofRows
private theorem box27516_6_gram31_right_eq : splitChild? row27516Orientation.signs box27516_6_gram30_left 0 0 1 9 (108524268366935) true = box27516_6_gram31_right := by decide +kernel

private def box27516_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram31_left.bind (run row27516Orientation.signs 15 0x706276917190706276917190609470624031609481937691439196419031))).map Grid.toRows)
private def box27516_6_gram32_run0 : Option (Grid 12) := box27516_6_gram32_run0Rows.map Grid.ofRows
private theorem box27516_6_gram32_run0_eq : (box27516_6_gram31_left.bind (run row27516Orientation.signs 15 0x706276917190706276917190609470624031609481937691439196419031)) = box27516_6_gram32_run0 := by decide +kernel

private theorem box27516_6_gram32_run : box27516_6_gram31_left.bind (run row27516Orientation.signs 15 0x706276917190706276917190609470624031609481937691439196419031) = box27516_6_gram32_run0 :=
  box27516_6_gram32_run0_eq

private def box27516_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram32_run0 0 0 5 9 (-93427984500321) false).map Grid.toRows)
private def box27516_6_gram32_left : Option (Grid 12) := box27516_6_gram32_leftRows.map Grid.ofRows
private theorem box27516_6_gram32_left_eq : splitChild? row27516Orientation.signs box27516_6_gram32_run0 0 0 5 9 (-93427984500321) false = box27516_6_gram32_left := by decide +kernel

private def box27516_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram32_run0 0 0 5 9 (-93427984500321) true).map Grid.toRows)
private def box27516_6_gram32_right : Option (Grid 12) := box27516_6_gram32_rightRows.map Grid.ofRows
private theorem box27516_6_gram32_right_eq : splitChild? row27516Orientation.signs box27516_6_gram32_run0 0 0 5 9 (-93427984500321) true = box27516_6_gram32_right := by decide +kernel

private def box27516_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram32_left.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_6_gram33_run0 : Option (Grid 12) := box27516_6_gram33_run0Rows.map Grid.ofRows
private theorem box27516_6_gram33_run0_eq : (box27516_6_gram32_left.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_6_gram33_run0 := by decide +kernel

private theorem box27516_6_gram33_run : box27516_6_gram32_left.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_6_gram33_run0 :=
  box27516_6_gram33_run0_eq

private def box27516_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram33_run0 0 0 1 9 (98739301754924) false).map Grid.toRows)
private def box27516_6_gram33_left : Option (Grid 12) := box27516_6_gram33_leftRows.map Grid.ofRows
private theorem box27516_6_gram33_left_eq : splitChild? row27516Orientation.signs box27516_6_gram33_run0 0 0 1 9 (98739301754924) false = box27516_6_gram33_left := by decide +kernel

private def box27516_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram33_run0 0 0 1 9 (98739301754924) true).map Grid.toRows)
private def box27516_6_gram33_right : Option (Grid 12) := box27516_6_gram33_rightRows.map Grid.ofRows
private theorem box27516_6_gram33_right_eq : splitChild? row27516Orientation.signs box27516_6_gram33_run0 0 0 1 9 (98739301754924) true = box27516_6_gram33_right := by decide +kernel

private def box27516_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram33_left.bind (run row27516Orientation.signs 32 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a7609470628261874196418641759071902180827021609740612075a86094706286917691859184918091874196414031719061207194609484938193439196419031))).map Grid.toRows)
private def box27516_6_gram34_run0 : Option (Grid 12) := box27516_6_gram34_run0Rows.map Grid.ofRows
private theorem box27516_6_gram34_run0_eq : (box27516_6_gram33_left.bind (run row27516Orientation.signs 32 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a7609470628261874196418641759071902180827021609740612075a86094706286917691859184918091874196414031719061207194609484938193439196419031)) = box27516_6_gram34_run0 := by decide +kernel

private def box27516_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram34_run0.bind (run row27516Orientation.signs 25 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a76094))).map Grid.toRows)
private def box27516_6_gram34_run32 : Option (Grid 12) := box27516_6_gram34_run32Rows.map Grid.ofRows
private theorem box27516_6_gram34_run32_eq : (box27516_6_gram34_run0.bind (run row27516Orientation.signs 25 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a76094)) = box27516_6_gram34_run32 := by decide +kernel

private theorem box27516_6_gram34_run : box27516_6_gram33_left.bind (run row27516Orientation.signs 57 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a7609470628261874196418641759071902180827021609740612075a86094706286917691859184918091874196414031719061207194609484938193439196419031) = box27516_6_gram34_run32 :=
  run_from_eq row27516Orientation.signs 32 25 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a7609470628261874196418641759071902180827021609740612075a86094706286917691859184918091874196414031719061207194609484938193439196419031 box27516_6_gram34_run0_eq (box27516_6_gram34_run32_eq)

def box27516_6_gram34 : Tree 12 := .close 57 0x507475b3b763b753b76270626391509154815461b26150617651734163416021759071902180612065b975a873a885a7609470628261874196418641759071902180827021609740612075a86094706286917691859184918091874196414031719061207194609484938193439196419031
private theorem box27516_6_gram34_checked : box27516_6_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram34_run (by decide +kernel)

private def box27516_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram33_right.bind (run row27516Orientation.signs 32 0x612060949672769192818261923171902180827097408740823086206120321060947062869176919641719021808270974087409230823061203210609470627691809140317190216084938193439196419031))).map Grid.toRows)
private def box27516_6_gram35_run0 : Option (Grid 12) := box27516_6_gram35_run0Rows.map Grid.ofRows
private theorem box27516_6_gram35_run0_eq : (box27516_6_gram33_right.bind (run row27516Orientation.signs 32 0x612060949672769192818261923171902180827097408740823086206120321060947062869176919641719021808270974087409230823061203210609470627691809140317190216084938193439196419031)) = box27516_6_gram35_run0 := by decide +kernel

private def box27516_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram35_run0.bind (run row27516Orientation.signs 10 0x6120609496727691928182619231719021808270))).map Grid.toRows)
private def box27516_6_gram35_run32 : Option (Grid 12) := box27516_6_gram35_run32Rows.map Grid.ofRows
private theorem box27516_6_gram35_run32_eq : (box27516_6_gram35_run0.bind (run row27516Orientation.signs 10 0x6120609496727691928182619231719021808270)) = box27516_6_gram35_run32 := by decide +kernel

private theorem box27516_6_gram35_run : box27516_6_gram33_right.bind (run row27516Orientation.signs 42 0x612060949672769192818261923171902180827097408740823086206120321060947062869176919641719021808270974087409230823061203210609470627691809140317190216084938193439196419031) = box27516_6_gram35_run32 :=
  run_from_eq row27516Orientation.signs 32 10 0x612060949672769192818261923171902180827097408740823086206120321060947062869176919641719021808270974087409230823061203210609470627691809140317190216084938193439196419031 box27516_6_gram35_run0_eq (box27516_6_gram35_run32_eq)

def box27516_6_gram35 : Tree 12 := .close 42 0x612060949672769192818261923171902180827097408740823086206120321060947062869176919641719021808270974087409230823061203210609470627691809140317190216084938193439196419031
private theorem box27516_6_gram35_checked : box27516_6_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram35_run (by decide +kernel)

def box27516_6_gram33 : Tree 12 := .split 3 0x86b9b8958593 1 9 (98739301754924) box27516_6_gram34 box27516_6_gram35
private theorem box27516_6_gram33_checked : box27516_6_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram33_run box27516_6_gram33_left_eq box27516_6_gram33_right_eq box27516_6_gram34_checked box27516_6_gram35_checked

private theorem box27516_6_gram36_run : box27516_6_gram32_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram32_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram32_right

private def box27516_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram32_right 0 0 1 9 (98739301754924) false).map Grid.toRows)
private def box27516_6_gram36_left : Option (Grid 12) := box27516_6_gram36_leftRows.map Grid.ofRows
private theorem box27516_6_gram36_left_eq : splitChild? row27516Orientation.signs box27516_6_gram32_right 0 0 1 9 (98739301754924) false = box27516_6_gram36_left := by decide +kernel

private def box27516_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram32_right 0 0 1 9 (98739301754924) true).map Grid.toRows)
private def box27516_6_gram36_right : Option (Grid 12) := box27516_6_gram36_rightRows.map Grid.ofRows
private theorem box27516_6_gram36_right_eq : splitChild? row27516Orientation.signs box27516_6_gram32_right 0 0 1 9 (98739301754924) true = box27516_6_gram36_right := by decide +kernel

private def box27516_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram36_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150918741))).map Grid.toRows)
private def box27516_6_gram37_run0 : Option (Grid 12) := box27516_6_gram37_run0Rows.map Grid.ofRows
private theorem box27516_6_gram37_run0_eq : (box27516_6_gram36_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150918741)) = box27516_6_gram37_run0 := by decide +kernel

private theorem box27516_6_gram37_run : box27516_6_gram36_left.bind (run row27516Orientation.signs 10 0x80a7a097a095a9858593a0835391809150918741) = box27516_6_gram37_run0 :=
  box27516_6_gram37_run0_eq

def box27516_6_gram37 : Tree 12 := .close 10 0x80a7a097a095a9858593a0835391809150918741
private theorem box27516_6_gram37_checked : box27516_6_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram37_run (by decide +kernel)

private def box27516_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram36_right.bind (run row27516Orientation.signs 32 0x7640762070a880a7a095a9856094706276918591809150918741503140317190a970a095a9856094859384938193a0837062769153914391809150914091964190317190))).map Grid.toRows)
private def box27516_6_gram38_run0 : Option (Grid 12) := box27516_6_gram38_run0Rows.map Grid.ofRows
private theorem box27516_6_gram38_run0_eq : (box27516_6_gram36_right.bind (run row27516Orientation.signs 32 0x7640762070a880a7a095a9856094706276918591809150918741503140317190a970a095a9856094859384938193a0837062769153914391809150914091964190317190)) = box27516_6_gram38_run0 := by decide +kernel

private def box27516_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram38_run0.bind (run row27516Orientation.signs 2 0x76407620))).map Grid.toRows)
private def box27516_6_gram38_run32 : Option (Grid 12) := box27516_6_gram38_run32Rows.map Grid.ofRows
private theorem box27516_6_gram38_run32_eq : (box27516_6_gram38_run0.bind (run row27516Orientation.signs 2 0x76407620)) = box27516_6_gram38_run32 := by decide +kernel

private theorem box27516_6_gram38_run : box27516_6_gram36_right.bind (run row27516Orientation.signs 34 0x7640762070a880a7a095a9856094706276918591809150918741503140317190a970a095a9856094859384938193a0837062769153914391809150914091964190317190) = box27516_6_gram38_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x7640762070a880a7a095a9856094706276918591809150918741503140317190a970a095a9856094859384938193a0837062769153914391809150914091964190317190 box27516_6_gram38_run0_eq (box27516_6_gram38_run32_eq)

def box27516_6_gram38 : Tree 12 := .close 34 0x7640762070a880a7a095a9856094706276918591809150918741503140317190a970a095a9856094859384938193a0837062769153914391809150914091964190317190
private theorem box27516_6_gram38_checked : box27516_6_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram38_run (by decide +kernel)

def box27516_6_gram36 : Tree 12 := .split 0 0x0 1 9 (98739301754924) box27516_6_gram37 box27516_6_gram38
private theorem box27516_6_gram36_checked : box27516_6_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram36_run box27516_6_gram36_left_eq box27516_6_gram36_right_eq box27516_6_gram37_checked box27516_6_gram38_checked

def box27516_6_gram32 : Tree 12 := .split 15 0x706276917190706276917190609470624031609481937691439196419031 5 9 (-93427984500321) box27516_6_gram33 box27516_6_gram36
private theorem box27516_6_gram32_checked : box27516_6_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram32_run box27516_6_gram32_left_eq box27516_6_gram32_right_eq box27516_6_gram33_checked box27516_6_gram36_checked

private def box27516_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram31_right.bind (run row27516Orientation.signs 18 0x602182a77062216076406120609480918741b4314031b19584938193b09396b143919031))).map Grid.toRows)
private def box27516_6_gram39_run0 : Option (Grid 12) := box27516_6_gram39_run0Rows.map Grid.ofRows
private theorem box27516_6_gram39_run0_eq : (box27516_6_gram31_right.bind (run row27516Orientation.signs 18 0x602182a77062216076406120609480918741b4314031b19584938193b09396b143919031)) = box27516_6_gram39_run0 := by decide +kernel

private theorem box27516_6_gram39_run : box27516_6_gram31_right.bind (run row27516Orientation.signs 18 0x602182a77062216076406120609480918741b4314031b19584938193b09396b143919031) = box27516_6_gram39_run0 :=
  box27516_6_gram39_run0_eq

private def box27516_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram39_run0 0 0 5 9 (-93427984500321) false).map Grid.toRows)
private def box27516_6_gram39_left : Option (Grid 12) := box27516_6_gram39_leftRows.map Grid.ofRows
private theorem box27516_6_gram39_left_eq : splitChild? row27516Orientation.signs box27516_6_gram39_run0 0 0 5 9 (-93427984500321) false = box27516_6_gram39_left := by decide +kernel

private def box27516_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram39_run0 0 0 5 9 (-93427984500321) true).map Grid.toRows)
private def box27516_6_gram39_right : Option (Grid 12) := box27516_6_gram39_rightRows.map Grid.ofRows
private theorem box27516_6_gram39_right_eq : splitChild? row27516Orientation.signs box27516_6_gram39_run0 0 0 5 9 (-93427984500321) true = box27516_6_gram39_right := by decide +kernel

private def box27516_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram39_left.bind (run row27516Orientation.signs 30 0x612021b6619460949672764292819231423121903280824092b642b682b1b891b481b2619230b2103210b895b195b095b094b4538591549150912160))).map Grid.toRows)
private def box27516_6_gram40_run0 : Option (Grid 12) := box27516_6_gram40_run0Rows.map Grid.ofRows
private theorem box27516_6_gram40_run0_eq : (box27516_6_gram39_left.bind (run row27516Orientation.signs 30 0x612021b6619460949672764292819231423121903280824092b642b682b1b891b481b2619230b2103210b895b195b095b094b4538591549150912160)) = box27516_6_gram40_run0 := by decide +kernel

private theorem box27516_6_gram40_run : box27516_6_gram39_left.bind (run row27516Orientation.signs 30 0x612021b6619460949672764292819231423121903280824092b642b682b1b891b481b2619230b2103210b895b195b095b094b4538591549150912160) = box27516_6_gram40_run0 :=
  box27516_6_gram40_run0_eq

def box27516_6_gram40 : Tree 12 := .close 30 0x612021b6619460949672764292819231423121903280824092b642b682b1b891b481b2619230b2103210b895b195b095b094b4538591549150912160
private theorem box27516_6_gram40_checked : box27516_6_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram40_run (by decide +kernel)

private def box27516_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram39_right.bind (run row27516Orientation.signs 4 0xb0313210b1958593))).map Grid.toRows)
private def box27516_6_gram41_run0 : Option (Grid 12) := box27516_6_gram41_run0Rows.map Grid.ofRows
private theorem box27516_6_gram41_run0_eq : (box27516_6_gram39_right.bind (run row27516Orientation.signs 4 0xb0313210b1958593)) = box27516_6_gram41_run0 := by decide +kernel

private theorem box27516_6_gram41_run : box27516_6_gram39_right.bind (run row27516Orientation.signs 4 0xb0313210b1958593) = box27516_6_gram41_run0 :=
  box27516_6_gram41_run0_eq

private def box27516_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram41_run0 0 0 1 9 (118309234978946) false).map Grid.toRows)
private def box27516_6_gram41_left : Option (Grid 12) := box27516_6_gram41_leftRows.map Grid.ofRows
private theorem box27516_6_gram41_left_eq : splitChild? row27516Orientation.signs box27516_6_gram41_run0 0 0 1 9 (118309234978946) false = box27516_6_gram41_left := by decide +kernel

private def box27516_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram41_run0 0 0 1 9 (118309234978946) true).map Grid.toRows)
private def box27516_6_gram41_right : Option (Grid 12) := box27516_6_gram41_rightRows.map Grid.ofRows
private theorem box27516_6_gram41_right_eq : splitChild? row27516Orientation.signs box27516_6_gram41_run0 0 0 1 9 (118309234978946) true = box27516_6_gram41_right := by decide +kernel

private def box27516_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram41_left.bind (run row27516Orientation.signs 32 0x97b575b3b753b792b26192619231219097406120321075a892b66094b762706276918591b2618741964173419231403171902180827097408740923082306120b210b0956094849381937062769143918091509190317190))).map Grid.toRows)
private def box27516_6_gram42_run0 : Option (Grid 12) := box27516_6_gram42_run0Rows.map Grid.ofRows
private theorem box27516_6_gram42_run0_eq : (box27516_6_gram41_left.bind (run row27516Orientation.signs 32 0x97b575b3b753b792b26192619231219097406120321075a892b66094b762706276918591b2618741964173419231403171902180827097408740923082306120b210b0956094849381937062769143918091509190317190)) = box27516_6_gram42_run0 := by decide +kernel

private def box27516_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram42_run0.bind (run row27516Orientation.signs 12 0x97b575b3b753b792b26192619231219097406120321075a8))).map Grid.toRows)
private def box27516_6_gram42_run32 : Option (Grid 12) := box27516_6_gram42_run32Rows.map Grid.ofRows
private theorem box27516_6_gram42_run32_eq : (box27516_6_gram42_run0.bind (run row27516Orientation.signs 12 0x97b575b3b753b792b26192619231219097406120321075a8)) = box27516_6_gram42_run32 := by decide +kernel

private theorem box27516_6_gram42_run : box27516_6_gram41_left.bind (run row27516Orientation.signs 44 0x97b575b3b753b792b26192619231219097406120321075a892b66094b762706276918591b2618741964173419231403171902180827097408740923082306120b210b0956094849381937062769143918091509190317190) = box27516_6_gram42_run32 :=
  run_from_eq row27516Orientation.signs 32 12 0x97b575b3b753b792b26192619231219097406120321075a892b66094b762706276918591b2618741964173419231403171902180827097408740923082306120b210b0956094849381937062769143918091509190317190 box27516_6_gram42_run0_eq (box27516_6_gram42_run32_eq)

def box27516_6_gram42 : Tree 12 := .close 44 0x97b575b3b753b792b26192619231219097406120321075a892b66094b762706276918591b2618741964173419231403171902180827097408740923082306120b210b0956094849381937062769143918091509190317190
private theorem box27516_6_gram42_checked : box27516_6_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram42_run (by decide +kernel)

private def box27516_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram41_right.bind (run row27516Orientation.signs 14 0x321032b621b663b1b2616120b210b195b0956394609496b150919031))).map Grid.toRows)
private def box27516_6_gram43_run0 : Option (Grid 12) := box27516_6_gram43_run0Rows.map Grid.ofRows
private theorem box27516_6_gram43_run0_eq : (box27516_6_gram41_right.bind (run row27516Orientation.signs 14 0x321032b621b663b1b2616120b210b195b0956394609496b150919031)) = box27516_6_gram43_run0 := by decide +kernel

private theorem box27516_6_gram43_run : box27516_6_gram41_right.bind (run row27516Orientation.signs 14 0x321032b621b663b1b2616120b210b195b0956394609496b150919031) = box27516_6_gram43_run0 :=
  box27516_6_gram43_run0_eq

def box27516_6_gram43 : Tree 12 := .close 14 0x321032b621b663b1b2616120b210b195b0956394609496b150919031
private theorem box27516_6_gram43_checked : box27516_6_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram43_run (by decide +kernel)

def box27516_6_gram41 : Tree 12 := .split 4 0xb0313210b1958593 1 9 (118309234978946) box27516_6_gram42 box27516_6_gram43
private theorem box27516_6_gram41_checked : box27516_6_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram41_run box27516_6_gram41_left_eq box27516_6_gram41_right_eq box27516_6_gram42_checked box27516_6_gram43_checked

def box27516_6_gram39 : Tree 12 := .split 18 0x602182a77062216076406120609480918741b4314031b19584938193b09396b143919031 5 9 (-93427984500321) box27516_6_gram40 box27516_6_gram41
private theorem box27516_6_gram39_checked : box27516_6_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram39_run box27516_6_gram39_left_eq box27516_6_gram39_right_eq box27516_6_gram40_checked box27516_6_gram41_checked

def box27516_6_gram31 : Tree 12 := .split 0 0x0 1 9 (108524268366935) box27516_6_gram32 box27516_6_gram39
private theorem box27516_6_gram31_checked : box27516_6_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram31_run box27516_6_gram31_left_eq box27516_6_gram31_right_eq box27516_6_gram32_checked box27516_6_gram39_checked

private theorem box27516_6_gram44_run : box27516_6_gram30_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram30_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram30_right

private def box27516_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_right 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27516_6_gram44_left : Option (Grid 12) := box27516_6_gram44_leftRows.map Grid.ofRows
private theorem box27516_6_gram44_left_eq : splitChild? row27516Orientation.signs box27516_6_gram30_right 0 0 1 9 (108524268366935) false = box27516_6_gram44_left := by decide +kernel

private def box27516_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram30_right 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27516_6_gram44_right : Option (Grid 12) := box27516_6_gram44_rightRows.map Grid.ofRows
private theorem box27516_6_gram44_right_eq : splitChild? row27516Orientation.signs box27516_6_gram30_right 0 0 1 9 (108524268366935) true = box27516_6_gram44_right := by decide +kernel

private def box27516_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram44_left.bind (run row27516Orientation.signs 32 0x85a787a585938741854153417590719075a887a58593706276918491549187418541759054907190719460948193706276915491539143916091509196419031))).map Grid.toRows)
private def box27516_6_gram45_run0 : Option (Grid 12) := box27516_6_gram45_run0Rows.map Grid.ofRows
private theorem box27516_6_gram45_run0_eq : (box27516_6_gram44_left.bind (run row27516Orientation.signs 32 0x85a787a585938741854153417590719075a887a58593706276918491549187418541759054907190719460948193706276915491539143916091509196419031)) = box27516_6_gram45_run0 := by decide +kernel

private theorem box27516_6_gram45_run : box27516_6_gram44_left.bind (run row27516Orientation.signs 32 0x85a787a585938741854153417590719075a887a58593706276918491549187418541759054907190719460948193706276915491539143916091509196419031) = box27516_6_gram45_run0 :=
  box27516_6_gram45_run0_eq

def box27516_6_gram45 : Tree 12 := .close 32 0x85a787a585938741854153417590719075a887a58593706276918491549187418541759054907190719460948193706276915491539143916091509196419031
private theorem box27516_6_gram45_checked : box27516_6_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram45_run (by decide +kernel)

private def box27516_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram44_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031))).map Grid.toRows)
private def box27516_6_gram46_run0 : Option (Grid 12) := box27516_6_gram46_run0Rows.map Grid.ofRows
private theorem box27516_6_gram46_run0_eq : (box27516_6_gram44_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031)) = box27516_6_gram46_run0 := by decide +kernel

private theorem box27516_6_gram46_run : box27516_6_gram44_right.bind (run row27516Orientation.signs 10 0x879070627640609480914031819396b143919031) = box27516_6_gram46_run0 :=
  box27516_6_gram46_run0_eq

private def box27516_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram46_run0 0 0 5 9 (-72466876953366) false).map Grid.toRows)
private def box27516_6_gram46_left : Option (Grid 12) := box27516_6_gram46_leftRows.map Grid.ofRows
private theorem box27516_6_gram46_left_eq : splitChild? row27516Orientation.signs box27516_6_gram46_run0 0 0 5 9 (-72466876953366) false = box27516_6_gram46_left := by decide +kernel

private def box27516_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram46_run0 0 0 5 9 (-72466876953366) true).map Grid.toRows)
private def box27516_6_gram46_right : Option (Grid 12) := box27516_6_gram46_rightRows.map Grid.ofRows
private theorem box27516_6_gram46_right_eq : splitChild? row27516Orientation.signs box27516_6_gram46_run0 0 0 5 9 (-72466876953366) true = box27516_6_gram46_right := by decide +kernel

private theorem box27516_6_gram47_run : box27516_6_gram46_left.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram46_left :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram46_left

private def box27516_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram46_left 0 0 1 9 (118309234978946) false).map Grid.toRows)
private def box27516_6_gram47_left : Option (Grid 12) := box27516_6_gram47_leftRows.map Grid.ofRows
private theorem box27516_6_gram47_left_eq : splitChild? row27516Orientation.signs box27516_6_gram46_left 0 0 1 9 (118309234978946) false = box27516_6_gram47_left := by decide +kernel

private def box27516_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram46_left 0 0 1 9 (118309234978946) true).map Grid.toRows)
private def box27516_6_gram47_right : Option (Grid 12) := box27516_6_gram47_rightRows.map Grid.ofRows
private theorem box27516_6_gram47_right_eq : splitChild? row27516Orientation.signs box27516_6_gram46_left 0 0 1 9 (118309234978946) true = box27516_6_gram47_right := by decide +kernel

private def box27516_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram47_left.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190))).map Grid.toRows)
private def box27516_6_gram48_run0 : Option (Grid 12) := box27516_6_gram48_run0Rows.map Grid.ofRows
private theorem box27516_6_gram48_run0_eq : (box27516_6_gram47_left.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190)) = box27516_6_gram48_run0 := by decide +kernel

private theorem box27516_6_gram48_run : box27516_6_gram47_left.bind (run row27516Orientation.signs 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190) = box27516_6_gram48_run0 :=
  box27516_6_gram48_run0_eq

def box27516_6_gram48 : Tree 12 := .close 15 0xa980a970974070a8a095a9858593a0837062769153918091509190317190
private theorem box27516_6_gram48_checked : box27516_6_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram48_run (by decide +kernel)

private def box27516_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram47_right.bind (run row27516Orientation.signs 9 0x61206094964140316120609496b143919031))).map Grid.toRows)
private def box27516_6_gram49_run0 : Option (Grid 12) := box27516_6_gram49_run0Rows.map Grid.ofRows
private theorem box27516_6_gram49_run0_eq : (box27516_6_gram47_right.bind (run row27516Orientation.signs 9 0x61206094964140316120609496b143919031)) = box27516_6_gram49_run0 := by decide +kernel

private theorem box27516_6_gram49_run : box27516_6_gram47_right.bind (run row27516Orientation.signs 9 0x61206094964140316120609496b143919031) = box27516_6_gram49_run0 :=
  box27516_6_gram49_run0_eq

def box27516_6_gram49 : Tree 12 := .close 9 0x61206094964140316120609496b143919031
private theorem box27516_6_gram49_checked : box27516_6_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram49_run (by decide +kernel)

def box27516_6_gram47 : Tree 12 := .split 0 0x0 1 9 (118309234978946) box27516_6_gram48 box27516_6_gram49
private theorem box27516_6_gram47_checked : box27516_6_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram47_run box27516_6_gram47_left_eq box27516_6_gram47_right_eq box27516_6_gram48_checked box27516_6_gram49_checked

private def box27516_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram46_right.bind (run row27516Orientation.signs 8 0x86b175a8b895859186b9b895b1958593))).map Grid.toRows)
private def box27516_6_gram50_run0 : Option (Grid 12) := box27516_6_gram50_run0Rows.map Grid.ofRows
private theorem box27516_6_gram50_run0_eq : (box27516_6_gram46_right.bind (run row27516Orientation.signs 8 0x86b175a8b895859186b9b895b1958593)) = box27516_6_gram50_run0 := by decide +kernel

private theorem box27516_6_gram50_run : box27516_6_gram46_right.bind (run row27516Orientation.signs 8 0x86b175a8b895859186b9b895b1958593) = box27516_6_gram50_run0 :=
  box27516_6_gram50_run0_eq

private def box27516_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram50_run0 0 0 1 9 (118309234978946) false).map Grid.toRows)
private def box27516_6_gram50_left : Option (Grid 12) := box27516_6_gram50_leftRows.map Grid.ofRows
private theorem box27516_6_gram50_left_eq : splitChild? row27516Orientation.signs box27516_6_gram50_run0 0 0 1 9 (118309234978946) false = box27516_6_gram50_left := by decide +kernel

private def box27516_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram50_run0 0 0 1 9 (118309234978946) true).map Grid.toRows)
private def box27516_6_gram50_right : Option (Grid 12) := box27516_6_gram50_rightRows.map Grid.ofRows
private theorem box27516_6_gram50_right_eq : splitChild? row27516Orientation.signs box27516_6_gram50_run0 0 0 1 9 (118309234978946) true = box27516_6_gram50_right := by decide +kernel

private def box27516_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram50_left.bind (run row27516Orientation.signs 9 0xa097a0957095a9858593a083539150919031))).map Grid.toRows)
private def box27516_6_gram51_run0 : Option (Grid 12) := box27516_6_gram51_run0Rows.map Grid.ofRows
private theorem box27516_6_gram51_run0_eq : (box27516_6_gram50_left.bind (run row27516Orientation.signs 9 0xa097a0957095a9858593a083539150919031)) = box27516_6_gram51_run0 := by decide +kernel

private theorem box27516_6_gram51_run : box27516_6_gram50_left.bind (run row27516Orientation.signs 9 0xa097a0957095a9858593a083539150919031) = box27516_6_gram51_run0 :=
  box27516_6_gram51_run0_eq

def box27516_6_gram51 : Tree 12 := .close 9 0xa097a0957095a9858593a083539150919031
private theorem box27516_6_gram51_checked : box27516_6_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram51_run (by decide +kernel)

private def box27516_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram50_right.bind (run row27516Orientation.signs 32 0x806460728691769180918671403197a087a087907190a980974076407620612070a8a095a9856094859384938193a083706296b176918591539143918091509190317190))).map Grid.toRows)
private def box27516_6_gram52_run0 : Option (Grid 12) := box27516_6_gram52_run0Rows.map Grid.ofRows
private theorem box27516_6_gram52_run0_eq : (box27516_6_gram50_right.bind (run row27516Orientation.signs 32 0x806460728691769180918671403197a087a087907190a980974076407620612070a8a095a9856094859384938193a083706296b176918591539143918091509190317190)) = box27516_6_gram52_run0 := by decide +kernel

private def box27516_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram52_run0.bind (run row27516Orientation.signs 2 0x80646072))).map Grid.toRows)
private def box27516_6_gram52_run32 : Option (Grid 12) := box27516_6_gram52_run32Rows.map Grid.ofRows
private theorem box27516_6_gram52_run32_eq : (box27516_6_gram52_run0.bind (run row27516Orientation.signs 2 0x80646072)) = box27516_6_gram52_run32 := by decide +kernel

private theorem box27516_6_gram52_run : box27516_6_gram50_right.bind (run row27516Orientation.signs 34 0x806460728691769180918671403197a087a087907190a980974076407620612070a8a095a9856094859384938193a083706296b176918591539143918091509190317190) = box27516_6_gram52_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x806460728691769180918671403197a087a087907190a980974076407620612070a8a095a9856094859384938193a083706296b176918591539143918091509190317190 box27516_6_gram52_run0_eq (box27516_6_gram52_run32_eq)

def box27516_6_gram52 : Tree 12 := .close 34 0x806460728691769180918671403197a087a087907190a980974076407620612070a8a095a9856094859384938193a083706296b176918591539143918091509190317190
private theorem box27516_6_gram52_checked : box27516_6_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram52_run (by decide +kernel)

def box27516_6_gram50 : Tree 12 := .split 8 0x86b175a8b895859186b9b895b1958593 1 9 (118309234978946) box27516_6_gram51 box27516_6_gram52
private theorem box27516_6_gram50_checked : box27516_6_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram50_run box27516_6_gram50_left_eq box27516_6_gram50_right_eq box27516_6_gram51_checked box27516_6_gram52_checked

def box27516_6_gram46 : Tree 12 := .split 10 0x879070627640609480914031819396b143919031 5 9 (-72466876953366) box27516_6_gram47 box27516_6_gram50
private theorem box27516_6_gram46_checked : box27516_6_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram46_run box27516_6_gram46_left_eq box27516_6_gram46_right_eq box27516_6_gram47_checked box27516_6_gram50_checked

def box27516_6_gram44 : Tree 12 := .split 0 0x0 1 9 (108524268366935) box27516_6_gram45 box27516_6_gram46
private theorem box27516_6_gram44_checked : box27516_6_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram44_run box27516_6_gram44_left_eq box27516_6_gram44_right_eq box27516_6_gram45_checked box27516_6_gram46_checked

def box27516_6_gram30 : Tree 12 := .split 2 0x40314391 5 9 (-82947430726843) box27516_6_gram31 box27516_6_gram44
private theorem box27516_6_gram30_checked : box27516_6_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram30_run box27516_6_gram30_left_eq box27516_6_gram30_right_eq box27516_6_gram31_checked box27516_6_gram44_checked

def box27516_6_gram22 : Tree 12 := .split 0 0x0 1 9 (88954335142914) box27516_6_gram23 box27516_6_gram30
private theorem box27516_6_gram22_checked : box27516_6_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram22_run box27516_6_gram22_left_eq box27516_6_gram22_right_eq box27516_6_gram23_checked box27516_6_gram30_checked

private theorem box27516_6_gram53_run : box27516_6_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram21_right

private def box27516_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_right 0 0 1 9 (88954335142914) false).map Grid.toRows)
private def box27516_6_gram53_left : Option (Grid 12) := box27516_6_gram53_leftRows.map Grid.ofRows
private theorem box27516_6_gram53_left_eq : splitChild? row27516Orientation.signs box27516_6_gram21_right 0 0 1 9 (88954335142914) false = box27516_6_gram53_left := by decide +kernel

private def box27516_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram21_right 0 0 1 9 (88954335142914) true).map Grid.toRows)
private def box27516_6_gram53_right : Option (Grid 12) := box27516_6_gram53_rightRows.map Grid.ofRows
private theorem box27516_6_gram53_right_eq : splitChild? row27516Orientation.signs box27516_6_gram21_right 0 0 1 9 (88954335142914) true = box27516_6_gram53_right := by decide +kernel

private def box27516_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram53_left.bind (run row27516Orientation.signs 11 0x75a885a787a575918741854175415490719481935091))).map Grid.toRows)
private def box27516_6_gram54_run0 : Option (Grid 12) := box27516_6_gram54_run0Rows.map Grid.ofRows
private theorem box27516_6_gram54_run0_eq : (box27516_6_gram53_left.bind (run row27516Orientation.signs 11 0x75a885a787a575918741854175415490719481935091)) = box27516_6_gram54_run0 := by decide +kernel

private theorem box27516_6_gram54_run : box27516_6_gram53_left.bind (run row27516Orientation.signs 11 0x75a885a787a575918741854175415490719481935091) = box27516_6_gram54_run0 :=
  box27516_6_gram54_run0_eq

def box27516_6_gram54 : Tree 12 := .close 11 0x75a885a787a575918741854175415490719481935091
private theorem box27516_6_gram54_checked : box27516_6_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram54_run (by decide +kernel)

private def box27516_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram53_right.bind (run row27516Orientation.signs 3 0x403143919031))).map Grid.toRows)
private def box27516_6_gram55_run0 : Option (Grid 12) := box27516_6_gram55_run0Rows.map Grid.ofRows
private theorem box27516_6_gram55_run0_eq : (box27516_6_gram53_right.bind (run row27516Orientation.signs 3 0x403143919031)) = box27516_6_gram55_run0 := by decide +kernel

private theorem box27516_6_gram55_run : box27516_6_gram53_right.bind (run row27516Orientation.signs 3 0x403143919031) = box27516_6_gram55_run0 :=
  box27516_6_gram55_run0_eq

private def box27516_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram55_run0 0 0 5 9 (-41025215632933) false).map Grid.toRows)
private def box27516_6_gram55_left : Option (Grid 12) := box27516_6_gram55_leftRows.map Grid.ofRows
private theorem box27516_6_gram55_left_eq : splitChild? row27516Orientation.signs box27516_6_gram55_run0 0 0 5 9 (-41025215632933) false = box27516_6_gram55_left := by decide +kernel

private def box27516_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram55_run0 0 0 5 9 (-41025215632933) true).map Grid.toRows)
private def box27516_6_gram55_right : Option (Grid 12) := box27516_6_gram55_rightRows.map Grid.ofRows
private theorem box27516_6_gram55_right_eq : splitChild? row27516Orientation.signs box27516_6_gram55_run0 0 0 5 9 (-41025215632933) true = box27516_6_gram55_right := by decide +kernel

private theorem box27516_6_gram56_run : box27516_6_gram55_left.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram55_left :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram55_left

private def box27516_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram55_left 0 0 1 9 (108524268366935) false).map Grid.toRows)
private def box27516_6_gram56_left : Option (Grid 12) := box27516_6_gram56_leftRows.map Grid.ofRows
private theorem box27516_6_gram56_left_eq : splitChild? row27516Orientation.signs box27516_6_gram55_left 0 0 1 9 (108524268366935) false = box27516_6_gram56_left := by decide +kernel

private def box27516_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram55_left 0 0 1 9 (108524268366935) true).map Grid.toRows)
private def box27516_6_gram56_right : Option (Grid 12) := box27516_6_gram56_rightRows.map Grid.ofRows
private theorem box27516_6_gram56_right_eq : splitChild? row27516Orientation.signs box27516_6_gram55_left 0 0 1 9 (108524268366935) true = box27516_6_gram56_right := by decide +kernel

private def box27516_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram56_left.bind (run row27516Orientation.signs 16 0x85a787a585938741534175905490719481937062769143916091509196419031))).map Grid.toRows)
private def box27516_6_gram57_run0 : Option (Grid 12) := box27516_6_gram57_run0Rows.map Grid.ofRows
private theorem box27516_6_gram57_run0_eq : (box27516_6_gram56_left.bind (run row27516Orientation.signs 16 0x85a787a585938741534175905490719481937062769143916091509196419031)) = box27516_6_gram57_run0 := by decide +kernel

private theorem box27516_6_gram57_run : box27516_6_gram56_left.bind (run row27516Orientation.signs 16 0x85a787a585938741534175905490719481937062769143916091509196419031) = box27516_6_gram57_run0 :=
  box27516_6_gram57_run0_eq

def box27516_6_gram57 : Tree 12 := .close 16 0x85a787a585938741534175905490719481937062769143916091509196419031
private theorem box27516_6_gram57_checked : box27516_6_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram57_run (by decide +kernel)

private def box27516_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram56_right.bind (run row27516Orientation.signs 26 0x80a7a097a0957062a9807640a095a98560949654549180916051874185414031549084938193a083549143918091509140919031))).map Grid.toRows)
private def box27516_6_gram58_run0 : Option (Grid 12) := box27516_6_gram58_run0Rows.map Grid.ofRows
private theorem box27516_6_gram58_run0_eq : (box27516_6_gram56_right.bind (run row27516Orientation.signs 26 0x80a7a097a0957062a9807640a095a98560949654549180916051874185414031549084938193a083549143918091509140919031)) = box27516_6_gram58_run0 := by decide +kernel

private theorem box27516_6_gram58_run : box27516_6_gram56_right.bind (run row27516Orientation.signs 26 0x80a7a097a0957062a9807640a095a98560949654549180916051874185414031549084938193a083549143918091509140919031) = box27516_6_gram58_run0 :=
  box27516_6_gram58_run0_eq

def box27516_6_gram58 : Tree 12 := .close 26 0x80a7a097a0957062a9807640a095a98560949654549180916051874185414031549084938193a083549143918091509140919031
private theorem box27516_6_gram58_checked : box27516_6_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram58_run (by decide +kernel)

def box27516_6_gram56 : Tree 12 := .split 0 0x0 1 9 (108524268366935) box27516_6_gram57 box27516_6_gram58
private theorem box27516_6_gram56_checked : box27516_6_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram56_run box27516_6_gram56_left_eq box27516_6_gram56_right_eq box27516_6_gram57_checked box27516_6_gram58_checked

private def box27516_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram55_right.bind (run row27516Orientation.signs 9 0x956065106094965460515031549053b95091))).map Grid.toRows)
private def box27516_6_gram59_run0 : Option (Grid 12) := box27516_6_gram59_run0Rows.map Grid.ofRows
private theorem box27516_6_gram59_run0_eq : (box27516_6_gram55_right.bind (run row27516Orientation.signs 9 0x956065106094965460515031549053b95091)) = box27516_6_gram59_run0 := by decide +kernel

private theorem box27516_6_gram59_run : box27516_6_gram55_right.bind (run row27516Orientation.signs 9 0x956065106094965460515031549053b95091) = box27516_6_gram59_run0 :=
  box27516_6_gram59_run0_eq

def box27516_6_gram59 : Tree 12 := .close 9 0x956065106094965460515031549053b95091
private theorem box27516_6_gram59_checked : box27516_6_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram59_run (by decide +kernel)

def box27516_6_gram55 : Tree 12 := .split 3 0x403143919031 5 9 (-41025215632933) box27516_6_gram56 box27516_6_gram59
private theorem box27516_6_gram55_checked : box27516_6_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram55_run box27516_6_gram55_left_eq box27516_6_gram55_right_eq box27516_6_gram56_checked box27516_6_gram59_checked

def box27516_6_gram53 : Tree 12 := .split 0 0x0 1 9 (88954335142914) box27516_6_gram54 box27516_6_gram55
private theorem box27516_6_gram53_checked : box27516_6_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram53_run box27516_6_gram53_left_eq box27516_6_gram53_right_eq box27516_6_gram54_checked box27516_6_gram55_checked

def box27516_6_gram21 : Tree 12 := .split 1 0x7194 5 9 (-61986323179888) box27516_6_gram22 box27516_6_gram53
private theorem box27516_6_gram21_checked : box27516_6_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram21_run box27516_6_gram21_left_eq box27516_6_gram21_right_eq box27516_6_gram22_checked box27516_6_gram53_checked

private def box27516_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_6_gram60_run0 : Option (Grid 12) := box27516_6_gram60_run0Rows.map Grid.ofRows
private theorem box27516_6_gram60_run0_eq : (box27516_6_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_6_gram60_run0 := by decide +kernel

private theorem box27516_6_gram60_run : box27516_6_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_6_gram60_run0 :=
  box27516_6_gram60_run0_eq

private def box27516_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram60_run0 0 0 5 9 (-61986323179888) false).map Grid.toRows)
private def box27516_6_gram60_left : Option (Grid 12) := box27516_6_gram60_leftRows.map Grid.ofRows
private theorem box27516_6_gram60_left_eq : splitChild? row27516Orientation.signs box27516_6_gram60_run0 0 0 5 9 (-61986323179888) false = box27516_6_gram60_left := by decide +kernel

private def box27516_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram60_run0 0 0 5 9 (-61986323179888) true).map Grid.toRows)
private def box27516_6_gram60_right : Option (Grid 12) := box27516_6_gram60_rightRows.map Grid.ofRows
private theorem box27516_6_gram60_right_eq : splitChild? row27516Orientation.signs box27516_6_gram60_run0 0 0 5 9 (-61986323179888) true = box27516_6_gram60_right := by decide +kernel

private def box27516_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram60_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_6_gram61_run0 : Option (Grid 12) := box27516_6_gram61_run0Rows.map Grid.ofRows
private theorem box27516_6_gram61_run0_eq : (box27516_6_gram60_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_6_gram61_run0 := by decide +kernel

private theorem box27516_6_gram61_run : box27516_6_gram60_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_6_gram61_run0 :=
  box27516_6_gram61_run0_eq

private def box27516_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram61_run0 0 0 1 9 (153546636182261) false).map Grid.toRows)
private def box27516_6_gram61_left : Option (Grid 12) := box27516_6_gram61_leftRows.map Grid.ofRows
private theorem box27516_6_gram61_left_eq : splitChild? row27516Orientation.signs box27516_6_gram61_run0 0 0 1 9 (153546636182261) false = box27516_6_gram61_left := by decide +kernel

private def box27516_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram61_run0 0 0 1 9 (153546636182261) true).map Grid.toRows)
private def box27516_6_gram61_right : Option (Grid 12) := box27516_6_gram61_rightRows.map Grid.ofRows
private theorem box27516_6_gram61_right_eq : splitChild? row27516Orientation.signs box27516_6_gram61_run0 0 0 1 9 (153546636182261) true = box27516_6_gram61_right := by decide +kernel

private def box27516_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031))).map Grid.toRows)
private def box27516_6_gram62_run0 : Option (Grid 12) := box27516_6_gram62_run0Rows.map Grid.ofRows
private theorem box27516_6_gram62_run0_eq : (box27516_6_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031)) = box27516_6_gram62_run0 := by decide +kernel

private theorem box27516_6_gram62_run : box27516_6_gram61_left.bind (run row27516Orientation.signs 17 0x60212160612060944031602121606120639460944381403152108193439150919031) = box27516_6_gram62_run0 :=
  box27516_6_gram62_run0_eq

private def box27516_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram62_run0 0 0 5 9 (-82947430726843) false).map Grid.toRows)
private def box27516_6_gram62_left : Option (Grid 12) := box27516_6_gram62_leftRows.map Grid.ofRows
private theorem box27516_6_gram62_left_eq : splitChild? row27516Orientation.signs box27516_6_gram62_run0 0 0 5 9 (-82947430726843) false = box27516_6_gram62_left := by decide +kernel

private def box27516_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram62_run0 0 0 5 9 (-82947430726843) true).map Grid.toRows)
private def box27516_6_gram62_right : Option (Grid 12) := box27516_6_gram62_rightRows.map Grid.ofRows
private theorem box27516_6_gram62_right_eq : splitChild? row27516Orientation.signs box27516_6_gram62_run0 0 0 5 9 (-82947430726843) true = box27516_6_gram62_right := by decide +kernel

private def box27516_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram62_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram63_run0 : Option (Grid 12) := box27516_6_gram63_run0Rows.map Grid.ofRows
private theorem box27516_6_gram63_run0_eq : (box27516_6_gram62_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram63_run0 := by decide +kernel

private theorem box27516_6_gram63_run : box27516_6_gram62_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram63_run0 :=
  box27516_6_gram63_run0_eq

def box27516_6_gram63 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram63_checked : box27516_6_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram63_run (by decide +kernel)

private def box27516_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram62_right.bind (run row27516Orientation.signs 32 0x321021b6b29592653265639465b352b3b2615261923196216321213063206120321092b6609465b332b1b261963192312130632032b1b2616021216092303210b19560212160))).map Grid.toRows)
private def box27516_6_gram64_run0 : Option (Grid 12) := box27516_6_gram64_run0Rows.map Grid.ofRows
private theorem box27516_6_gram64_run0_eq : (box27516_6_gram62_right.bind (run row27516Orientation.signs 32 0x321021b6b29592653265639465b352b3b2615261923196216321213063206120321092b6609465b332b1b261963192312130632032b1b2616021216092303210b19560212160)) = box27516_6_gram64_run0 := by decide +kernel

private def box27516_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram64_run0.bind (run row27516Orientation.signs 3 0x321021b6b295))).map Grid.toRows)
private def box27516_6_gram64_run32 : Option (Grid 12) := box27516_6_gram64_run32Rows.map Grid.ofRows
private theorem box27516_6_gram64_run32_eq : (box27516_6_gram64_run0.bind (run row27516Orientation.signs 3 0x321021b6b295)) = box27516_6_gram64_run32 := by decide +kernel

private theorem box27516_6_gram64_run : box27516_6_gram62_right.bind (run row27516Orientation.signs 35 0x321021b6b29592653265639465b352b3b2615261923196216321213063206120321092b6609465b332b1b261963192312130632032b1b2616021216092303210b19560212160) = box27516_6_gram64_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x321021b6b29592653265639465b352b3b2615261923196216321213063206120321092b6609465b332b1b261963192312130632032b1b2616021216092303210b19560212160 box27516_6_gram64_run0_eq (box27516_6_gram64_run32_eq)

def box27516_6_gram64 : Tree 12 := .close 35 0x321021b6b29592653265639465b352b3b2615261923196216321213063206120321092b6609465b332b1b261963192312130632032b1b2616021216092303210b19560212160
private theorem box27516_6_gram64_checked : box27516_6_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram64_run (by decide +kernel)

def box27516_6_gram62 : Tree 12 := .split 17 0x60212160612060944031602121606120639460944381403152108193439150919031 5 9 (-82947430726843) box27516_6_gram63 box27516_6_gram64
private theorem box27516_6_gram62_checked : box27516_6_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram62_run box27516_6_gram62_left_eq box27516_6_gram62_right_eq box27516_6_gram63_checked box27516_6_gram64_checked

private def box27516_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram61_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_6_gram65_run0 : Option (Grid 12) := box27516_6_gram65_run0Rows.map Grid.ofRows
private theorem box27516_6_gram65_run0_eq : (box27516_6_gram61_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_6_gram65_run0 := by decide +kernel

private theorem box27516_6_gram65_run : box27516_6_gram61_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_6_gram65_run0 :=
  box27516_6_gram65_run0_eq

def box27516_6_gram65 : Tree 12 := .close 1 0x9051
private theorem box27516_6_gram65_checked : box27516_6_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram65_run (by decide +kernel)

def box27516_6_gram61 : Tree 12 := .split 1 0x65b9 1 9 (153546636182261) box27516_6_gram62 box27516_6_gram65
private theorem box27516_6_gram61_checked : box27516_6_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram61_run box27516_6_gram61_left_eq box27516_6_gram61_right_eq box27516_6_gram62_checked box27516_6_gram65_checked

private theorem box27516_6_gram66_run : box27516_6_gram60_right.bind (run row27516Orientation.signs 0 0x0) = box27516_6_gram60_right :=
  run_from_zero row27516Orientation.signs 0 box27516_6_gram60_right

private def box27516_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram60_right 0 0 1 9 (167234068039000) false).map Grid.toRows)
private def box27516_6_gram66_left : Option (Grid 12) := box27516_6_gram66_leftRows.map Grid.ofRows
private theorem box27516_6_gram66_left_eq : splitChild? row27516Orientation.signs box27516_6_gram60_right 0 0 1 9 (167234068039000) false = box27516_6_gram66_left := by decide +kernel

private def box27516_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram60_right 0 0 1 9 (167234068039000) true).map Grid.toRows)
private def box27516_6_gram66_right : Option (Grid 12) := box27516_6_gram66_rightRows.map Grid.ofRows
private theorem box27516_6_gram66_right_eq : splitChild? row27516Orientation.signs box27516_6_gram60_right 0 0 1 9 (167234068039000) true = box27516_6_gram66_right := by decide +kernel

private def box27516_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031))).map Grid.toRows)
private def box27516_6_gram67_run0 : Option (Grid 12) := box27516_6_gram67_run0Rows.map Grid.ofRows
private theorem box27516_6_gram67_run0_eq : (box27516_6_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031)) = box27516_6_gram67_run0 := by decide +kernel

private theorem box27516_6_gram67_run : box27516_6_gram66_left.bind (run row27516Orientation.signs 11 0x87907062764060944031438181938043439180919031) = box27516_6_gram67_run0 :=
  box27516_6_gram67_run0_eq

private def box27516_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram67_run0 0 0 5 9 (-41025215632933) false).map Grid.toRows)
private def box27516_6_gram67_left : Option (Grid 12) := box27516_6_gram67_leftRows.map Grid.ofRows
private theorem box27516_6_gram67_left_eq : splitChild? row27516Orientation.signs box27516_6_gram67_run0 0 0 5 9 (-41025215632933) false = box27516_6_gram67_left := by decide +kernel

private def box27516_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram67_run0 0 0 5 9 (-41025215632933) true).map Grid.toRows)
private def box27516_6_gram67_right : Option (Grid 12) := box27516_6_gram67_rightRows.map Grid.ofRows
private theorem box27516_6_gram67_right_eq : splitChild? row27516Orientation.signs box27516_6_gram67_run0 0 0 5 9 (-41025215632933) true = box27516_6_gram67_right := by decide +kernel

private def box27516_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram67_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_6_gram68_run0 : Option (Grid 12) := box27516_6_gram68_run0Rows.map Grid.ofRows
private theorem box27516_6_gram68_run0_eq : (box27516_6_gram67_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_6_gram68_run0 := by decide +kernel

private theorem box27516_6_gram68_run : box27516_6_gram67_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_6_gram68_run0 :=
  box27516_6_gram68_run0_eq

private def box27516_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram68_run0 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27516_6_gram68_left : Option (Grid 12) := box27516_6_gram68_leftRows.map Grid.ofRows
private theorem box27516_6_gram68_left_eq : splitChild? row27516Orientation.signs box27516_6_gram68_run0 0 0 1 9 (147664134814978) false = box27516_6_gram68_left := by decide +kernel

private def box27516_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram68_run0 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27516_6_gram68_right : Option (Grid 12) := box27516_6_gram68_rightRows.map Grid.ofRows
private theorem box27516_6_gram68_right_eq : splitChild? row27516Orientation.signs box27516_6_gram68_run0 0 0 1 9 (147664134814978) true = box27516_6_gram68_right := by decide +kernel

private def box27516_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram68_left.bind (run row27516Orientation.signs 26 0x908787a57590974075a885a787a57062879075909740764075a86094706287418031403187907640719460948193804343919031))).map Grid.toRows)
private def box27516_6_gram69_run0 : Option (Grid 12) := box27516_6_gram69_run0Rows.map Grid.ofRows
private theorem box27516_6_gram69_run0_eq : (box27516_6_gram68_left.bind (run row27516Orientation.signs 26 0x908787a57590974075a885a787a57062879075909740764075a86094706287418031403187907640719460948193804343919031)) = box27516_6_gram69_run0 := by decide +kernel

private theorem box27516_6_gram69_run : box27516_6_gram68_left.bind (run row27516Orientation.signs 26 0x908787a57590974075a885a787a57062879075909740764075a86094706287418031403187907640719460948193804343919031) = box27516_6_gram69_run0 :=
  box27516_6_gram69_run0_eq

def box27516_6_gram69 : Tree 12 := .close 26 0x908787a57590974075a885a787a57062879075909740764075a86094706287418031403187907640719460948193804343919031
private theorem box27516_6_gram69_checked : box27516_6_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram69_run (by decide +kernel)

private def box27516_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031))).map Grid.toRows)
private def box27516_6_gram70_run0 : Option (Grid 12) := box27516_6_gram70_run0Rows.map Grid.ofRows
private theorem box27516_6_gram70_run0_eq : (box27516_6_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031)) = box27516_6_gram70_run0 := by decide +kernel

private theorem box27516_6_gram70_run : box27516_6_gram68_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031) = box27516_6_gram70_run0 :=
  box27516_6_gram70_run0_eq

def box27516_6_gram70 : Tree 12 := .close 8 0x6120609440818031819396b184919031
private theorem box27516_6_gram70_checked : box27516_6_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram70_run (by decide +kernel)

def box27516_6_gram68 : Tree 12 := .split 1 0x8593 1 9 (147664134814978) box27516_6_gram69 box27516_6_gram70
private theorem box27516_6_gram68_checked : box27516_6_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram68_run box27516_6_gram68_left_eq box27516_6_gram68_right_eq box27516_6_gram69_checked box27516_6_gram70_checked

private def box27516_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram67_right.bind (run row27516Orientation.signs 2 0x85b953b9))).map Grid.toRows)
private def box27516_6_gram71_run0 : Option (Grid 12) := box27516_6_gram71_run0Rows.map Grid.ofRows
private theorem box27516_6_gram71_run0_eq : (box27516_6_gram67_right.bind (run row27516Orientation.signs 2 0x85b953b9)) = box27516_6_gram71_run0 := by decide +kernel

private theorem box27516_6_gram71_run : box27516_6_gram67_right.bind (run row27516Orientation.signs 2 0x85b953b9) = box27516_6_gram71_run0 :=
  box27516_6_gram71_run0_eq

private def box27516_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram71_run0 0 0 1 9 (147664134814978) false).map Grid.toRows)
private def box27516_6_gram71_left : Option (Grid 12) := box27516_6_gram71_leftRows.map Grid.ofRows
private theorem box27516_6_gram71_left_eq : splitChild? row27516Orientation.signs box27516_6_gram71_run0 0 0 1 9 (147664134814978) false = box27516_6_gram71_left := by decide +kernel

private def box27516_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_6_gram71_run0 0 0 1 9 (147664134814978) true).map Grid.toRows)
private def box27516_6_gram71_right : Option (Grid 12) := box27516_6_gram71_rightRows.map Grid.ofRows
private theorem box27516_6_gram71_right_eq : splitChild? row27516Orientation.signs box27516_6_gram71_run0 0 0 1 9 (147664134814978) true = box27516_6_gram71_right := by decide +kernel

private def box27516_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram71_left.bind (run row27516Orientation.signs 25 0x408787a584938043706243818541543180314031879075905490764075a86094859384938193549153914391809150919031))).map Grid.toRows)
private def box27516_6_gram72_run0 : Option (Grid 12) := box27516_6_gram72_run0Rows.map Grid.ofRows
private theorem box27516_6_gram72_run0_eq : (box27516_6_gram71_left.bind (run row27516Orientation.signs 25 0x408787a584938043706243818541543180314031879075905490764075a86094859384938193549153914391809150919031)) = box27516_6_gram72_run0 := by decide +kernel

private theorem box27516_6_gram72_run : box27516_6_gram71_left.bind (run row27516Orientation.signs 25 0x408787a584938043706243818541543180314031879075905490764075a86094859384938193549153914391809150919031) = box27516_6_gram72_run0 :=
  box27516_6_gram72_run0_eq

def box27516_6_gram72 : Tree 12 := .close 25 0x408787a584938043706243818541543180314031879075905490764075a86094859384938193549153914391809150919031
private theorem box27516_6_gram72_checked : box27516_6_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box27516_6_gram72_run (by decide +kernel)

private def box27516_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031))).map Grid.toRows)
private def box27516_6_gram73_run0 : Option (Grid 12) := box27516_6_gram73_run0Rows.map Grid.ofRows
private theorem box27516_6_gram73_run0_eq : (box27516_6_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031)) = box27516_6_gram73_run0 := by decide +kernel

private theorem box27516_6_gram73_run : box27516_6_gram71_right.bind (run row27516Orientation.signs 8 0x6120609440818031819396b184919031) = box27516_6_gram73_run0 :=
  box27516_6_gram73_run0_eq

def box27516_6_gram73 : Tree 12 := .close 8 0x6120609440818031819396b184919031
private theorem box27516_6_gram73_checked : box27516_6_gram73.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram73_run (by decide +kernel)

def box27516_6_gram71 : Tree 12 := .split 2 0x85b953b9 1 9 (147664134814978) box27516_6_gram72 box27516_6_gram73
private theorem box27516_6_gram71_checked : box27516_6_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram71_run box27516_6_gram71_left_eq box27516_6_gram71_right_eq box27516_6_gram72_checked box27516_6_gram73_checked

def box27516_6_gram67 : Tree 12 := .split 11 0x87907062764060944031438181938043439180919031 5 9 (-41025215632933) box27516_6_gram68 box27516_6_gram71
private theorem box27516_6_gram67_checked : box27516_6_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box27516_6_gram67_run box27516_6_gram67_left_eq box27516_6_gram67_right_eq box27516_6_gram68_checked box27516_6_gram71_checked

private def box27516_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_6_gram66_right.bind (run row27516Orientation.signs 20 0x321021b621b332b1b26121606120b210321060944081b03180312160b1938193804396b14391b091))).map Grid.toRows)
private def box27516_6_gram74_run0 : Option (Grid 12) := box27516_6_gram74_run0Rows.map Grid.ofRows
private theorem box27516_6_gram74_run0_eq : (box27516_6_gram66_right.bind (run row27516Orientation.signs 20 0x321021b621b332b1b26121606120b210321060944081b03180312160b1938193804396b14391b091)) = box27516_6_gram74_run0 := by decide +kernel

private theorem box27516_6_gram74_run : box27516_6_gram66_right.bind (run row27516Orientation.signs 20 0x321021b621b332b1b26121606120b210321060944081b03180312160b1938193804396b14391b091) = box27516_6_gram74_run0 :=
  box27516_6_gram74_run0_eq

def box27516_6_gram74 : Tree 12 := .close 20 0x321021b621b332b1b26121606120b210321060944081b03180312160b1938193804396b14391b091
private theorem box27516_6_gram74_checked : box27516_6_gram74.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box27516_6_gram74_run (by decide +kernel)

def box27516_6_gram66 : Tree 12 := .split 0 0x0 1 9 (167234068039000) box27516_6_gram67 box27516_6_gram74
private theorem box27516_6_gram66_checked : box27516_6_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram66_run box27516_6_gram66_left_eq box27516_6_gram66_right_eq box27516_6_gram67_checked box27516_6_gram74_checked

def box27516_6_gram60 : Tree 12 := .split 1 0x96b1 5 9 (-61986323179888) box27516_6_gram61 box27516_6_gram66
private theorem box27516_6_gram60_checked : box27516_6_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram60_run box27516_6_gram60_left_eq box27516_6_gram60_right_eq box27516_6_gram61_checked box27516_6_gram66_checked

def box27516_6_gram20 : Tree 12 := .split 0 0x0 1 9 (128094201590957) box27516_6_gram21 box27516_6_gram60
theorem box27516_6_gram20_checked : box27516_6_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_6_gram20_run box27516_6_gram20_left_eq box27516_6_gram20_right_eq box27516_6_gram21_checked box27516_6_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

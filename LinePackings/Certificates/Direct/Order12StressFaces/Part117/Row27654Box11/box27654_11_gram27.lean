module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram26_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_11_gram27_run0 : Option (Grid 12) := box27654_11_gram27_run0Rows.map Grid.ofRows
private theorem box27654_11_gram27_run0_eq : (box27654_11_gram26_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_11_gram27_run0 := by decide +kernel

private theorem box27654_11_gram27_run : box27654_11_gram26_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_11_gram27_run0 :=
  box27654_11_gram27_run0_eq

private def box27654_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram27_run0 0 0 1 7 (-79974951329477) false).map Grid.toRows)
private def box27654_11_gram27_left : Option (Grid 12) := box27654_11_gram27_leftRows.map Grid.ofRows
private theorem box27654_11_gram27_left_eq : splitChild? row27654Orientation.signs box27654_11_gram27_run0 0 0 1 7 (-79974951329477) false = box27654_11_gram27_left := by decide +kernel

private def box27654_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram27_run0 0 0 1 7 (-79974951329477) true).map Grid.toRows)
private def box27654_11_gram27_right : Option (Grid 12) := box27654_11_gram27_rightRows.map Grid.ofRows
private theorem box27654_11_gram27_right_eq : splitChild? row27654Orientation.signs box27654_11_gram27_run0 0 0 1 7 (-79974951329477) true = box27654_11_gram27_right := by decide +kernel

private def box27654_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram27_left.bind (run row27654Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27654_11_gram28_run0 : Option (Grid 12) := box27654_11_gram28_run0Rows.map Grid.ofRows
private theorem box27654_11_gram28_run0_eq : (box27654_11_gram27_left.bind (run row27654Orientation.signs 1 0x8471)) = box27654_11_gram28_run0 := by decide +kernel

private theorem box27654_11_gram28_run : box27654_11_gram27_left.bind (run row27654Orientation.signs 1 0x8471) = box27654_11_gram28_run0 :=
  box27654_11_gram28_run0_eq

private def box27654_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram28_run0 0 0 0 7 (86328809951820) false).map Grid.toRows)
private def box27654_11_gram28_left : Option (Grid 12) := box27654_11_gram28_leftRows.map Grid.ofRows
private theorem box27654_11_gram28_left_eq : splitChild? row27654Orientation.signs box27654_11_gram28_run0 0 0 0 7 (86328809951820) false = box27654_11_gram28_left := by decide +kernel

private def box27654_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram28_run0 0 0 0 7 (86328809951820) true).map Grid.toRows)
private def box27654_11_gram28_right : Option (Grid 12) := box27654_11_gram28_rightRows.map Grid.ofRows
private theorem box27654_11_gram28_right_eq : splitChild? row27654Orientation.signs box27654_11_gram28_run0 0 0 0 7 (86328809951820) true = box27654_11_gram28_right := by decide +kernel

private def box27654_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720))).map Grid.toRows)
private def box27654_11_gram29_run0 : Option (Grid 12) := box27654_11_gram29_run0Rows.map Grid.ofRows
private theorem box27654_11_gram29_run0_eq : (box27654_11_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720)) = box27654_11_gram29_run0 := by decide +kernel

private theorem box27654_11_gram29_run : box27654_11_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b08480728790849098709740b074807240718720) = box27654_11_gram29_run0 :=
  box27654_11_gram29_run0_eq

def box27654_11_gram29 : Tree 12 := .close 11 0x80b7b08480728790849098709740b074807240718720
private theorem box27654_11_gram29_checked : box27654_11_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram29_run (by decide +kernel)

private theorem box27654_11_gram30_run : box27654_11_gram28_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram28_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram28_right

private def box27654_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram28_right 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27654_11_gram30_left : Option (Grid 12) := box27654_11_gram30_leftRows.map Grid.ofRows
private theorem box27654_11_gram30_left_eq : splitChild? row27654Orientation.signs box27654_11_gram28_right 0 0 1 7 (-89054781483540) false = box27654_11_gram30_left := by decide +kernel

private def box27654_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram28_right 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27654_11_gram30_right : Option (Grid 12) := box27654_11_gram30_rightRows.map Grid.ofRows
private theorem box27654_11_gram30_right_eq : splitChild? row27654Orientation.signs box27654_11_gram28_right 0 0 1 7 (-89054781483540) true = box27654_11_gram30_right := by decide +kernel

private def box27654_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram30_left.bind (run row27654Orientation.signs 26 0xb0a4b084a45184908450a15085b7a095859384938072a052507187909870435097409540b0745074547150714071974187212170))).map Grid.toRows)
private def box27654_11_gram31_run0 : Option (Grid 12) := box27654_11_gram31_run0Rows.map Grid.ofRows
private theorem box27654_11_gram31_run0_eq : (box27654_11_gram30_left.bind (run row27654Orientation.signs 26 0xb0a4b084a45184908450a15085b7a095859384938072a052507187909870435097409540b0745074547150714071974187212170)) = box27654_11_gram31_run0 := by decide +kernel

private theorem box27654_11_gram31_run : box27654_11_gram30_left.bind (run row27654Orientation.signs 26 0xb0a4b084a45184908450a15085b7a095859384938072a052507187909870435097409540b0745074547150714071974187212170) = box27654_11_gram31_run0 :=
  box27654_11_gram31_run0_eq

def box27654_11_gram31 : Tree 12 := .close 26 0xb0a4b084a45184908450a15085b7a095859384938072a052507187909870435097409540b0745074547150714071974187212170
private theorem box27654_11_gram31_checked : box27654_11_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram31_run (by decide +kernel)

private def box27654_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram30_right.bind (run row27654Orientation.signs 21 0x80b4b0848072879084909870b0a5a0958072a052507187218790215097409540b0745074547150714071))).map Grid.toRows)
private def box27654_11_gram32_run0 : Option (Grid 12) := box27654_11_gram32_run0Rows.map Grid.ofRows
private theorem box27654_11_gram32_run0_eq : (box27654_11_gram30_right.bind (run row27654Orientation.signs 21 0x80b4b0848072879084909870b0a5a0958072a052507187218790215097409540b0745074547150714071)) = box27654_11_gram32_run0 := by decide +kernel

private theorem box27654_11_gram32_run : box27654_11_gram30_right.bind (run row27654Orientation.signs 21 0x80b4b0848072879084909870b0a5a0958072a052507187218790215097409540b0745074547150714071) = box27654_11_gram32_run0 :=
  box27654_11_gram32_run0_eq

def box27654_11_gram32 : Tree 12 := .close 21 0x80b4b0848072879084909870b0a5a0958072a052507187218790215097409540b0745074547150714071
private theorem box27654_11_gram32_checked : box27654_11_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram32_run (by decide +kernel)

def box27654_11_gram30 : Tree 12 := .split 0 0x0 1 7 (-89054781483540) box27654_11_gram31 box27654_11_gram32
private theorem box27654_11_gram30_checked : box27654_11_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram30_run box27654_11_gram30_left_eq box27654_11_gram30_right_eq box27654_11_gram31_checked box27654_11_gram32_checked

def box27654_11_gram28 : Tree 12 := .split 1 0x8471 0 7 (86328809951820) box27654_11_gram29 box27654_11_gram30
private theorem box27654_11_gram28_checked : box27654_11_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram28_run box27654_11_gram28_left_eq box27654_11_gram28_right_eq box27654_11_gram29_checked box27654_11_gram30_checked

private def box27654_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram27_right.bind (run row27654Orientation.signs 15 0x80b7b084b074849098708470807197409730872073108072407173518710))).map Grid.toRows)
private def box27654_11_gram33_run0 : Option (Grid 12) := box27654_11_gram33_run0Rows.map Grid.ofRows
private theorem box27654_11_gram33_run0_eq : (box27654_11_gram27_right.bind (run row27654Orientation.signs 15 0x80b7b084b074849098708470807197409730872073108072407173518710)) = box27654_11_gram33_run0 := by decide +kernel

private theorem box27654_11_gram33_run : box27654_11_gram27_right.bind (run row27654Orientation.signs 15 0x80b7b084b074849098708470807197409730872073108072407173518710) = box27654_11_gram33_run0 :=
  box27654_11_gram33_run0_eq

def box27654_11_gram33 : Tree 12 := .close 15 0x80b7b084b074849098708470807197409730872073108072407173518710
private theorem box27654_11_gram33_checked : box27654_11_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram33_run (by decide +kernel)

def box27654_11_gram27 : Tree 12 := .split 1 0x8072 1 7 (-79974951329477) box27654_11_gram28 box27654_11_gram33
theorem box27654_11_gram27_checked : box27654_11_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram27_run box27654_11_gram27_left_eq box27654_11_gram27_right_eq box27654_11_gram28_checked box27654_11_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

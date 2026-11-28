module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box05.Bounds

/-! # Gram checks for row 27516 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_5_gram20_run : box27516_5_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram0_right

private def box27516_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram0_right 0 0 1 9 (127459561297800) false).map Grid.toRows)
private def box27516_5_gram20_left : Option (Grid 12) := box27516_5_gram20_leftRows.map Grid.ofRows
private theorem box27516_5_gram20_left_eq : splitChild? row27516Orientation.signs box27516_5_gram0_right 0 0 1 9 (127459561297800) false = box27516_5_gram20_left := by decide +kernel

private def box27516_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram0_right 0 0 1 9 (127459561297800) true).map Grid.toRows)
private def box27516_5_gram20_right : Option (Grid 12) := box27516_5_gram20_rightRows.map Grid.ofRows
private theorem box27516_5_gram20_right_eq : splitChild? row27516Orientation.signs box27516_5_gram0_right 0 0 1 9 (127459561297800) true = box27516_5_gram20_right := by decide +kernel

private def box27516_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_5_gram21_run0 : Option (Grid 12) := box27516_5_gram21_run0Rows.map Grid.ofRows
private theorem box27516_5_gram21_run0_eq : (box27516_5_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_5_gram21_run0 := by decide +kernel

private theorem box27516_5_gram21_run : box27516_5_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_5_gram21_run0 :=
  box27516_5_gram21_run0_eq

private def box27516_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_run0 0 0 5 9 (-61350108031492) false).map Grid.toRows)
private def box27516_5_gram21_left : Option (Grid 12) := box27516_5_gram21_leftRows.map Grid.ofRows
private theorem box27516_5_gram21_left_eq : splitChild? row27516Orientation.signs box27516_5_gram21_run0 0 0 5 9 (-61350108031492) false = box27516_5_gram21_left := by decide +kernel

private def box27516_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_run0 0 0 5 9 (-61350108031492) true).map Grid.toRows)
private def box27516_5_gram21_right : Option (Grid 12) := box27516_5_gram21_rightRows.map Grid.ofRows
private theorem box27516_5_gram21_right_eq : splitChild? row27516Orientation.signs box27516_5_gram21_run0 0 0 5 9 (-61350108031492) true = box27516_5_gram21_right := by decide +kernel

private theorem box27516_5_gram22_run : box27516_5_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram21_left

private def box27516_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_left 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27516_5_gram22_left : Option (Grid 12) := box27516_5_gram22_leftRows.map Grid.ofRows
private theorem box27516_5_gram22_left_eq : splitChild? row27516Orientation.signs box27516_5_gram21_left 0 0 1 9 (88187092656645) false = box27516_5_gram22_left := by decide +kernel

private def box27516_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_left 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27516_5_gram22_right : Option (Grid 12) := box27516_5_gram22_rightRows.map Grid.ofRows
private theorem box27516_5_gram22_right_eq : splitChild? row27516Orientation.signs box27516_5_gram21_left 0 0 1 9 (88187092656645) true = box27516_5_gram22_right := by decide +kernel

private def box27516_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram22_left.bind (run row27516Orientation.signs 13 0x7062769150618741609481939641903140319184719484934391))).map Grid.toRows)
private def box27516_5_gram23_run0 : Option (Grid 12) := box27516_5_gram23_run0Rows.map Grid.ofRows
private theorem box27516_5_gram23_run0_eq : (box27516_5_gram22_left.bind (run row27516Orientation.signs 13 0x7062769150618741609481939641903140319184719484934391)) = box27516_5_gram23_run0 := by decide +kernel

private theorem box27516_5_gram23_run : box27516_5_gram22_left.bind (run row27516Orientation.signs 13 0x7062769150618741609481939641903140319184719484934391) = box27516_5_gram23_run0 :=
  box27516_5_gram23_run0_eq

private def box27516_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram23_run0 0 0 5 9 (-82533384928395) false).map Grid.toRows)
private def box27516_5_gram23_left : Option (Grid 12) := box27516_5_gram23_leftRows.map Grid.ofRows
private theorem box27516_5_gram23_left_eq : splitChild? row27516Orientation.signs box27516_5_gram23_run0 0 0 5 9 (-82533384928395) false = box27516_5_gram23_left := by decide +kernel

private def box27516_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram23_run0 0 0 5 9 (-82533384928395) true).map Grid.toRows)
private def box27516_5_gram23_right : Option (Grid 12) := box27516_5_gram23_rightRows.map Grid.ofRows
private theorem box27516_5_gram23_right_eq : splitChild? row27516Orientation.signs box27516_5_gram23_run0 0 0 5 9 (-82533384928395) true = box27516_5_gram23_right := by decide +kernel

private def box27516_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram23_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_5_gram24_run0 : Option (Grid 12) := box27516_5_gram24_run0Rows.map Grid.ofRows
private theorem box27516_5_gram24_run0_eq : (box27516_5_gram23_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_5_gram24_run0 := by decide +kernel

private theorem box27516_5_gram24_run : box27516_5_gram23_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_5_gram24_run0 :=
  box27516_5_gram24_run0_eq

private def box27516_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram24_run0 0 0 1 9 (69045828353561) false).map Grid.toRows)
private def box27516_5_gram24_left : Option (Grid 12) := box27516_5_gram24_leftRows.map Grid.ofRows
private theorem box27516_5_gram24_left_eq : splitChild? row27516Orientation.signs box27516_5_gram24_run0 0 0 1 9 (69045828353561) false = box27516_5_gram24_left := by decide +kernel

private def box27516_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram24_run0 0 0 1 9 (69045828353561) true).map Grid.toRows)
private def box27516_5_gram24_right : Option (Grid 12) := box27516_5_gram24_rightRows.map Grid.ofRows
private theorem box27516_5_gram24_right_eq : splitChild? row27516Orientation.signs box27516_5_gram24_run0 0 0 1 9 (69045828353561) true = box27516_5_gram24_right := by decide +kernel

private def box27516_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram24_left.bind (run row27516Orientation.signs 17 0x7640762070a8a095a985609485938093a08385915391a09180915091409196419041))).map Grid.toRows)
private def box27516_5_gram25_run0 : Option (Grid 12) := box27516_5_gram25_run0Rows.map Grid.ofRows
private theorem box27516_5_gram25_run0_eq : (box27516_5_gram24_left.bind (run row27516Orientation.signs 17 0x7640762070a8a095a985609485938093a08385915391a09180915091409196419041)) = box27516_5_gram25_run0 := by decide +kernel

private theorem box27516_5_gram25_run : box27516_5_gram24_left.bind (run row27516Orientation.signs 17 0x7640762070a8a095a985609485938093a08385915391a09180915091409196419041) = box27516_5_gram25_run0 :=
  box27516_5_gram25_run0_eq

def box27516_5_gram25 : Tree 12 := .close 17 0x7640762070a8a095a985609485938093a08385915391a09180915091409196419041
private theorem box27516_5_gram25_checked : box27516_5_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram25_run (by decide +kernel)

private def box27516_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram24_right.bind (run row27516Orientation.signs 32 0x705470627691549154907190547097507530762075a873a870a8a095a9857062769185918091509187417341503140317190609485938193a08370627691549153914391a091809196419031))).map Grid.toRows)
private def box27516_5_gram26_run0 : Option (Grid 12) := box27516_5_gram26_run0Rows.map Grid.ofRows
private theorem box27516_5_gram26_run0_eq : (box27516_5_gram24_right.bind (run row27516Orientation.signs 32 0x705470627691549154907190547097507530762075a873a870a8a095a9857062769185918091509187417341503140317190609485938193a08370627691549153914391a091809196419031)) = box27516_5_gram26_run0 := by decide +kernel

private def box27516_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram26_run0.bind (run row27516Orientation.signs 6 0x705470627691549154907190))).map Grid.toRows)
private def box27516_5_gram26_run32 : Option (Grid 12) := box27516_5_gram26_run32Rows.map Grid.ofRows
private theorem box27516_5_gram26_run32_eq : (box27516_5_gram26_run0.bind (run row27516Orientation.signs 6 0x705470627691549154907190)) = box27516_5_gram26_run32 := by decide +kernel

private theorem box27516_5_gram26_run : box27516_5_gram24_right.bind (run row27516Orientation.signs 38 0x705470627691549154907190547097507530762075a873a870a8a095a9857062769185918091509187417341503140317190609485938193a08370627691549153914391a091809196419031) = box27516_5_gram26_run32 :=
  run_from_eq row27516Orientation.signs 32 6 0x705470627691549154907190547097507530762075a873a870a8a095a9857062769185918091509187417341503140317190609485938193a08370627691549153914391a091809196419031 box27516_5_gram26_run0_eq (box27516_5_gram26_run32_eq)

def box27516_5_gram26 : Tree 12 := .close 38 0x705470627691549154907190547097507530762075a873a870a8a095a9857062769185918091509187417341503140317190609485938193a08370627691549153914391a091809196419031
private theorem box27516_5_gram26_checked : box27516_5_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram26_run (by decide +kernel)

def box27516_5_gram24 : Tree 12 := .split 1 0x8593 1 9 (69045828353561) box27516_5_gram25 box27516_5_gram26
private theorem box27516_5_gram24_checked : box27516_5_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram24_run box27516_5_gram24_left_eq box27516_5_gram24_right_eq box27516_5_gram25_checked box27516_5_gram26_checked

private def box27516_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram23_right.bind (run row27516Orientation.signs 9 0x85a787a5859353417590549075a885935091))).map Grid.toRows)
private def box27516_5_gram27_run0 : Option (Grid 12) := box27516_5_gram27_run0Rows.map Grid.ofRows
private theorem box27516_5_gram27_run0_eq : (box27516_5_gram23_right.bind (run row27516Orientation.signs 9 0x85a787a5859353417590549075a885935091)) = box27516_5_gram27_run0 := by decide +kernel

private theorem box27516_5_gram27_run : box27516_5_gram23_right.bind (run row27516Orientation.signs 9 0x85a787a5859353417590549075a885935091) = box27516_5_gram27_run0 :=
  box27516_5_gram27_run0_eq

def box27516_5_gram27 : Tree 12 := .close 9 0x85a787a5859353417590549075a885935091
private theorem box27516_5_gram27_checked : box27516_5_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram27_run (by decide +kernel)

def box27516_5_gram23 : Tree 12 := .split 13 0x7062769150618741609481939641903140319184719484934391 5 9 (-82533384928395) box27516_5_gram24 box27516_5_gram27
private theorem box27516_5_gram23_checked : box27516_5_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram23_run box27516_5_gram23_left_eq box27516_5_gram23_right_eq box27516_5_gram24_checked box27516_5_gram27_checked

private def box27516_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram22_right.bind (run row27516Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box27516_5_gram28_run0 : Option (Grid 12) := box27516_5_gram28_run0Rows.map Grid.ofRows
private theorem box27516_5_gram28_run0_eq : (box27516_5_gram22_right.bind (run row27516Orientation.signs 2 0x40314391)) = box27516_5_gram28_run0 := by decide +kernel

private theorem box27516_5_gram28_run : box27516_5_gram22_right.bind (run row27516Orientation.signs 2 0x40314391) = box27516_5_gram28_run0 :=
  box27516_5_gram28_run0_eq

private def box27516_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_run0 0 0 5 9 (-82533384928395) false).map Grid.toRows)
private def box27516_5_gram28_left : Option (Grid 12) := box27516_5_gram28_leftRows.map Grid.ofRows
private theorem box27516_5_gram28_left_eq : splitChild? row27516Orientation.signs box27516_5_gram28_run0 0 0 5 9 (-82533384928395) false = box27516_5_gram28_left := by decide +kernel

private def box27516_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_run0 0 0 5 9 (-82533384928395) true).map Grid.toRows)
private def box27516_5_gram28_right : Option (Grid 12) := box27516_5_gram28_rightRows.map Grid.ofRows
private theorem box27516_5_gram28_right_eq : splitChild? row27516Orientation.signs box27516_5_gram28_run0 0 0 5 9 (-82533384928395) true = box27516_5_gram28_right := by decide +kernel

private theorem box27516_5_gram29_run : box27516_5_gram28_left.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram28_left :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram28_left

private def box27516_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_left 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27516_5_gram29_left : Option (Grid 12) := box27516_5_gram29_leftRows.map Grid.ofRows
private theorem box27516_5_gram29_left_eq : splitChild? row27516Orientation.signs box27516_5_gram28_left 0 0 1 9 (107823326977222) false = box27516_5_gram29_left := by decide +kernel

private def box27516_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_left 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27516_5_gram29_right : Option (Grid 12) := box27516_5_gram29_rightRows.map Grid.ofRows
private theorem box27516_5_gram29_right_eq : splitChild? row27516Orientation.signs box27516_5_gram28_left 0 0 1 9 (107823326977222) true = box27516_5_gram29_right := by decide +kernel

private def box27516_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram29_left.bind (run row27516Orientation.signs 32 0x7062769187417341879071907062769171907062769171903210706276917190216060947062769180914031719065b96394719460948193a08343918091509196419031))).map Grid.toRows)
private def box27516_5_gram30_run0 : Option (Grid 12) := box27516_5_gram30_run0Rows.map Grid.ofRows
private theorem box27516_5_gram30_run0_eq : (box27516_5_gram29_left.bind (run row27516Orientation.signs 32 0x7062769187417341879071907062769171907062769171903210706276917190216060947062769180914031719065b96394719460948193a08343918091509196419031)) = box27516_5_gram30_run0 := by decide +kernel

private def box27516_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram30_run0.bind (run row27516Orientation.signs 2 0x70627691))).map Grid.toRows)
private def box27516_5_gram30_run32 : Option (Grid 12) := box27516_5_gram30_run32Rows.map Grid.ofRows
private theorem box27516_5_gram30_run32_eq : (box27516_5_gram30_run0.bind (run row27516Orientation.signs 2 0x70627691)) = box27516_5_gram30_run32 := by decide +kernel

private theorem box27516_5_gram30_run : box27516_5_gram29_left.bind (run row27516Orientation.signs 34 0x7062769187417341879071907062769171907062769171903210706276917190216060947062769180914031719065b96394719460948193a08343918091509196419031) = box27516_5_gram30_run32 :=
  run_from_eq row27516Orientation.signs 32 2 0x7062769187417341879071907062769171907062769171903210706276917190216060947062769180914031719065b96394719460948193a08343918091509196419031 box27516_5_gram30_run0_eq (box27516_5_gram30_run32_eq)

private def box27516_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram30_run32 0 0 5 9 (-93125023376847) false).map Grid.toRows)
private def box27516_5_gram30_left : Option (Grid 12) := box27516_5_gram30_leftRows.map Grid.ofRows
private theorem box27516_5_gram30_left_eq : splitChild? row27516Orientation.signs box27516_5_gram30_run32 0 0 5 9 (-93125023376847) false = box27516_5_gram30_left := by decide +kernel

private def box27516_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram30_run32 0 0 5 9 (-93125023376847) true).map Grid.toRows)
private def box27516_5_gram30_right : Option (Grid 12) := box27516_5_gram30_rightRows.map Grid.ofRows
private theorem box27516_5_gram30_right_eq : splitChild? row27516Orientation.signs box27516_5_gram30_run32 0 0 5 9 (-93125023376847) true = box27516_5_gram30_right := by decide +kernel

private def box27516_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram30_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_5_gram31_run0 : Option (Grid 12) := box27516_5_gram31_run0Rows.map Grid.ofRows
private theorem box27516_5_gram31_run0_eq : (box27516_5_gram30_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_5_gram31_run0 := by decide +kernel

private theorem box27516_5_gram31_run : box27516_5_gram30_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_5_gram31_run0 :=
  box27516_5_gram31_run0_eq

private def box27516_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram31_run0 0 0 1 9 (98005209816933) false).map Grid.toRows)
private def box27516_5_gram31_left : Option (Grid 12) := box27516_5_gram31_leftRows.map Grid.ofRows
private theorem box27516_5_gram31_left_eq : splitChild? row27516Orientation.signs box27516_5_gram31_run0 0 0 1 9 (98005209816933) false = box27516_5_gram31_left := by decide +kernel

private def box27516_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram31_run0 0 0 1 9 (98005209816933) true).map Grid.toRows)
private def box27516_5_gram31_right : Option (Grid 12) := box27516_5_gram31_rightRows.map Grid.ofRows
private theorem box27516_5_gram31_right_eq : splitChild? row27516Orientation.signs box27516_5_gram31_run0 0 0 1 9 (98005209816933) true = box27516_5_gram31_right := by decide +kernel

private def box27516_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram31_left.bind (run row27516Orientation.signs 23 0x80a7a097a095a985706276918591509150317190a9709740a095a98585938193a083706276915391809190317190))).map Grid.toRows)
private def box27516_5_gram32_run0 : Option (Grid 12) := box27516_5_gram32_run0Rows.map Grid.ofRows
private theorem box27516_5_gram32_run0_eq : (box27516_5_gram31_left.bind (run row27516Orientation.signs 23 0x80a7a097a095a985706276918591509150317190a9709740a095a98585938193a083706276915391809190317190)) = box27516_5_gram32_run0 := by decide +kernel

private theorem box27516_5_gram32_run : box27516_5_gram31_left.bind (run row27516Orientation.signs 23 0x80a7a097a095a985706276918591509150317190a9709740a095a98585938193a083706276915391809190317190) = box27516_5_gram32_run0 :=
  box27516_5_gram32_run0_eq

def box27516_5_gram32 : Tree 12 := .close 23 0x80a7a097a095a985706276918591509150317190a9709740a095a98585938193a083706276915391809190317190
private theorem box27516_5_gram32_checked : box27516_5_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram32_run (by decide +kernel)

private def box27516_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram31_right.bind (run row27516Orientation.signs 32 0x539885a787a5874175907190974075a885a770627691874175907190974075a86094706276918741403171906094849381937062769143914091964190317190))).map Grid.toRows)
private def box27516_5_gram33_run0 : Option (Grid 12) := box27516_5_gram33_run0Rows.map Grid.ofRows
private theorem box27516_5_gram33_run0_eq : (box27516_5_gram31_right.bind (run row27516Orientation.signs 32 0x539885a787a5874175907190974075a885a770627691874175907190974075a86094706276918741403171906094849381937062769143914091964190317190)) = box27516_5_gram33_run0 := by decide +kernel

private theorem box27516_5_gram33_run : box27516_5_gram31_right.bind (run row27516Orientation.signs 32 0x539885a787a5874175907190974075a885a770627691874175907190974075a86094706276918741403171906094849381937062769143914091964190317190) = box27516_5_gram33_run0 :=
  box27516_5_gram33_run0_eq

def box27516_5_gram33 : Tree 12 := .close 32 0x539885a787a5874175907190974075a885a770627691874175907190974075a86094706276918741403171906094849381937062769143914091964190317190
private theorem box27516_5_gram33_checked : box27516_5_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram33_run (by decide +kernel)

def box27516_5_gram31 : Tree 12 := .split 1 0x8593 1 9 (98005209816933) box27516_5_gram32 box27516_5_gram33
private theorem box27516_5_gram31_checked : box27516_5_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram31_run box27516_5_gram31_left_eq box27516_5_gram31_right_eq box27516_5_gram32_checked box27516_5_gram33_checked

private def box27516_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram30_right.bind (run row27516Orientation.signs 32 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3a073a970a398a095a073a970a398a073a970a398a095a073a970a398a095a073a970a398a095a9707395a0957590a97075a8a095a98585915031b39585935391))).map Grid.toRows)
private def box27516_5_gram34_run0 : Option (Grid 12) := box27516_5_gram34_run0Rows.map Grid.ofRows
private theorem box27516_5_gram34_run0_eq : (box27516_5_gram30_right.bind (run row27516Orientation.signs 32 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3a073a970a398a095a073a970a398a073a970a398a095a073a970a398a095a073a970a398a095a9707395a0957590a97075a8a095a98585915031b39585935391)) = box27516_5_gram34_run0 := by decide +kernel

private def box27516_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram34_run0.bind (run row27516Orientation.signs 32 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3))).map Grid.toRows)
private def box27516_5_gram34_run32 : Option (Grid 12) := box27516_5_gram34_run32Rows.map Grid.ofRows
private theorem box27516_5_gram34_run32_eq : (box27516_5_gram34_run0.bind (run row27516Orientation.signs 32 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3)) = box27516_5_gram34_run32 := by decide +kernel

private theorem box27516_5_gram34_run : box27516_5_gram30_right.bind (run row27516Orientation.signs 64 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3a073a970a398a095a073a970a398a073a970a398a095a073a970a398a095a073a970a398a095a9707395a0957590a97075a8a095a98585915031b39585935391) = box27516_5_gram34_run32 :=
  run_from_eq row27516Orientation.signs 32 32 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3a073a970a398a095a073a970a398a073a970a398a095a073a970a398a095a073a970a398a095a9707395a0957590a97075a8a095a98585915031b39585935391 box27516_5_gram34_run0_eq (box27516_5_gram34_run32_eq)

private def box27516_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram34_run32 0 0 1 9 (98005209816933) false).map Grid.toRows)
private def box27516_5_gram34_left : Option (Grid 12) := box27516_5_gram34_leftRows.map Grid.ofRows
private theorem box27516_5_gram34_left_eq : splitChild? row27516Orientation.signs box27516_5_gram34_run32 0 0 1 9 (98005209816933) false = box27516_5_gram34_left := by decide +kernel

private def box27516_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram34_run32 0 0 1 9 (98005209816933) true).map Grid.toRows)
private def box27516_5_gram34_right : Option (Grid 12) := box27516_5_gram34_rightRows.map Grid.ofRows
private theorem box27516_5_gram34_right_eq : splitChild? row27516Orientation.signs box27516_5_gram34_run32 0 0 1 9 (98005209816933) true = box27516_5_gram34_right := by decide +kernel

private def box27516_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram34_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram35_run0 : Option (Grid 12) := box27516_5_gram35_run0Rows.map Grid.ofRows
private theorem box27516_5_gram35_run0_eq : (box27516_5_gram34_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram35_run0 := by decide +kernel

private theorem box27516_5_gram35_run : box27516_5_gram34_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram35_run0 :=
  box27516_5_gram35_run0_eq

def box27516_5_gram35 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram35_checked : box27516_5_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram35_run (by decide +kernel)

private def box27516_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram34_right.bind (run row27516Orientation.signs 23 0x706560946574765476b365b3b7a375a35493ba53965363726072b762706254916391539143915091734175907190))).map Grid.toRows)
private def box27516_5_gram36_run0 : Option (Grid 12) := box27516_5_gram36_run0Rows.map Grid.ofRows
private theorem box27516_5_gram36_run0_eq : (box27516_5_gram34_right.bind (run row27516Orientation.signs 23 0x706560946574765476b365b3b7a375a35493ba53965363726072b762706254916391539143915091734175907190)) = box27516_5_gram36_run0 := by decide +kernel

private theorem box27516_5_gram36_run : box27516_5_gram34_right.bind (run row27516Orientation.signs 23 0x706560946574765476b365b3b7a375a35493ba53965363726072b762706254916391539143915091734175907190) = box27516_5_gram36_run0 :=
  box27516_5_gram36_run0_eq

def box27516_5_gram36 : Tree 12 := .close 23 0x706560946574765476b365b3b7a375a35493ba53965363726072b762706254916391539143915091734175907190
private theorem box27516_5_gram36_checked : box27516_5_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram36_run (by decide +kernel)

def box27516_5_gram34 : Tree 12 := .split 64 0xa398509776957395709565b375a3b2a3a983a273ba53637270627691a9707130a398ba957395a09575a3a983a970a3987395a09575a3a970a3987395a09575a3a073a970a398a095a073a970a398a073a970a398a095a073a970a398a095a073a970a398a095a9707395a0957590a97075a8a095a98585915031b39585935391 1 9 (98005209816933) box27516_5_gram35 box27516_5_gram36
private theorem box27516_5_gram34_checked : box27516_5_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram34_run box27516_5_gram34_left_eq box27516_5_gram34_right_eq box27516_5_gram35_checked box27516_5_gram36_checked

def box27516_5_gram30 : Tree 12 := .split 34 0x7062769187417341879071907062769171907062769171903210706276917190216060947062769180914031719065b96394719460948193a08343918091509196419031 5 9 (-93125023376847) box27516_5_gram31 box27516_5_gram34
private theorem box27516_5_gram30_checked : box27516_5_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram30_run box27516_5_gram30_left_eq box27516_5_gram30_right_eq box27516_5_gram31_checked box27516_5_gram34_checked

private def box27516_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram29_right.bind (run row27516Orientation.signs 12 0x60217062216076406120609440318493819396b143919031))).map Grid.toRows)
private def box27516_5_gram37_run0 : Option (Grid 12) := box27516_5_gram37_run0Rows.map Grid.ofRows
private theorem box27516_5_gram37_run0_eq : (box27516_5_gram29_right.bind (run row27516Orientation.signs 12 0x60217062216076406120609440318493819396b143919031)) = box27516_5_gram37_run0 := by decide +kernel

private theorem box27516_5_gram37_run : box27516_5_gram29_right.bind (run row27516Orientation.signs 12 0x60217062216076406120609440318493819396b143919031) = box27516_5_gram37_run0 :=
  box27516_5_gram37_run0_eq

private def box27516_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram37_run0 0 0 5 9 (-93125023376847) false).map Grid.toRows)
private def box27516_5_gram37_left : Option (Grid 12) := box27516_5_gram37_leftRows.map Grid.ofRows
private theorem box27516_5_gram37_left_eq : splitChild? row27516Orientation.signs box27516_5_gram37_run0 0 0 5 9 (-93125023376847) false = box27516_5_gram37_left := by decide +kernel

private def box27516_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram37_run0 0 0 5 9 (-93125023376847) true).map Grid.toRows)
private def box27516_5_gram37_right : Option (Grid 12) := box27516_5_gram37_rightRows.map Grid.ofRows
private theorem box27516_5_gram37_right_eq : splitChild? row27516Orientation.signs box27516_5_gram37_run0 0 0 5 9 (-93125023376847) true = box27516_5_gram37_right := by decide +kernel

private def box27516_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram37_left.bind (run row27516Orientation.signs 32 0xb062b06160316321602132902190924061206310321092b66394609496727642b261923142316021219092b642b6b210b095b094b481b261216092303210b895b19585938591509160212160))).map Grid.toRows)
private def box27516_5_gram38_run0 : Option (Grid 12) := box27516_5_gram38_run0Rows.map Grid.ofRows
private theorem box27516_5_gram38_run0_eq : (box27516_5_gram37_left.bind (run row27516Orientation.signs 32 0xb062b06160316321602132902190924061206310321092b66394609496727642b261923142316021219092b642b6b210b095b094b481b261216092303210b895b19585938591509160212160)) = box27516_5_gram38_run0 := by decide +kernel

private def box27516_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram38_run0.bind (run row27516Orientation.signs 6 0xb062b0616031632160213290))).map Grid.toRows)
private def box27516_5_gram38_run32 : Option (Grid 12) := box27516_5_gram38_run32Rows.map Grid.ofRows
private theorem box27516_5_gram38_run32_eq : (box27516_5_gram38_run0.bind (run row27516Orientation.signs 6 0xb062b0616031632160213290)) = box27516_5_gram38_run32 := by decide +kernel

private theorem box27516_5_gram38_run : box27516_5_gram37_left.bind (run row27516Orientation.signs 38 0xb062b06160316321602132902190924061206310321092b66394609496727642b261923142316021219092b642b6b210b095b094b481b261216092303210b895b19585938591509160212160) = box27516_5_gram38_run32 :=
  run_from_eq row27516Orientation.signs 32 6 0xb062b06160316321602132902190924061206310321092b66394609496727642b261923142316021219092b642b6b210b095b094b481b261216092303210b895b19585938591509160212160 box27516_5_gram38_run0_eq (box27516_5_gram38_run32_eq)

def box27516_5_gram38 : Tree 12 := .close 38 0xb062b06160316321602132902190924061206310321092b66394609496727642b261923142316021219092b642b6b210b095b094b481b261216092303210b895b19585938591509160212160
private theorem box27516_5_gram38_checked : box27516_5_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram38_run (by decide +kernel)

private def box27516_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram37_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_5_gram39_run0 : Option (Grid 12) := box27516_5_gram39_run0Rows.map Grid.ofRows
private theorem box27516_5_gram39_run0_eq : (box27516_5_gram37_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_5_gram39_run0 := by decide +kernel

private theorem box27516_5_gram39_run : box27516_5_gram37_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_5_gram39_run0 :=
  box27516_5_gram39_run0_eq

private def box27516_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram39_run0 0 0 1 9 (117641444137511) false).map Grid.toRows)
private def box27516_5_gram39_left : Option (Grid 12) := box27516_5_gram39_leftRows.map Grid.ofRows
private theorem box27516_5_gram39_left_eq : splitChild? row27516Orientation.signs box27516_5_gram39_run0 0 0 1 9 (117641444137511) false = box27516_5_gram39_left := by decide +kernel

private def box27516_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram39_run0 0 0 1 9 (117641444137511) true).map Grid.toRows)
private def box27516_5_gram39_right : Option (Grid 12) := box27516_5_gram39_rightRows.map Grid.ofRows
private theorem box27516_5_gram39_right_eq : splitChild? row27516Orientation.signs box27516_5_gram39_run0 0 0 1 9 (117641444137511) true = box27516_5_gram39_right := by decide +kernel

private def box27516_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram39_left.bind (run row27516Orientation.signs 29 0x408787a570627691874175907190974075a885a77062769180918741403175907190974075a86094849381937062769185914391874190317190))).map Grid.toRows)
private def box27516_5_gram40_run0 : Option (Grid 12) := box27516_5_gram40_run0Rows.map Grid.ofRows
private theorem box27516_5_gram40_run0_eq : (box27516_5_gram39_left.bind (run row27516Orientation.signs 29 0x408787a570627691874175907190974075a885a77062769180918741403175907190974075a86094849381937062769185914391874190317190)) = box27516_5_gram40_run0 := by decide +kernel

private theorem box27516_5_gram40_run : box27516_5_gram39_left.bind (run row27516Orientation.signs 29 0x408787a570627691874175907190974075a885a77062769180918741403175907190974075a86094849381937062769185914391874190317190) = box27516_5_gram40_run0 :=
  box27516_5_gram40_run0_eq

def box27516_5_gram40 : Tree 12 := .close 29 0x408787a570627691874175907190974075a885a77062769180918741403175907190974075a86094849381937062769185914391874190317190
private theorem box27516_5_gram40_checked : box27516_5_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram40_run (by decide +kernel)

private def box27516_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram39_right.bind (run row27516Orientation.signs 20 0x321032b621b66391b26161206310b210b395b195b0956394b0946094b45396b15491539150919031))).map Grid.toRows)
private def box27516_5_gram41_run0 : Option (Grid 12) := box27516_5_gram41_run0Rows.map Grid.ofRows
private theorem box27516_5_gram41_run0_eq : (box27516_5_gram39_right.bind (run row27516Orientation.signs 20 0x321032b621b66391b26161206310b210b395b195b0956394b0946094b45396b15491539150919031)) = box27516_5_gram41_run0 := by decide +kernel

private theorem box27516_5_gram41_run : box27516_5_gram39_right.bind (run row27516Orientation.signs 20 0x321032b621b66391b26161206310b210b395b195b0956394b0946094b45396b15491539150919031) = box27516_5_gram41_run0 :=
  box27516_5_gram41_run0_eq

def box27516_5_gram41 : Tree 12 := .close 20 0x321032b621b66391b26161206310b210b395b195b0956394b0946094b45396b15491539150919031
private theorem box27516_5_gram41_checked : box27516_5_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram41_run (by decide +kernel)

def box27516_5_gram39 : Tree 12 := .split 1 0x8593 1 9 (117641444137511) box27516_5_gram40 box27516_5_gram41
private theorem box27516_5_gram39_checked : box27516_5_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram39_run box27516_5_gram39_left_eq box27516_5_gram39_right_eq box27516_5_gram40_checked box27516_5_gram41_checked

def box27516_5_gram37 : Tree 12 := .split 12 0x60217062216076406120609440318493819396b143919031 5 9 (-93125023376847) box27516_5_gram38 box27516_5_gram39
private theorem box27516_5_gram37_checked : box27516_5_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram37_run box27516_5_gram37_left_eq box27516_5_gram37_right_eq box27516_5_gram38_checked box27516_5_gram39_checked

def box27516_5_gram29 : Tree 12 := .split 0 0x0 1 9 (107823326977222) box27516_5_gram30 box27516_5_gram37
private theorem box27516_5_gram29_checked : box27516_5_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram29_run box27516_5_gram29_left_eq box27516_5_gram29_right_eq box27516_5_gram30_checked box27516_5_gram37_checked

private theorem box27516_5_gram42_run : box27516_5_gram28_right.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram28_right :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram28_right

private def box27516_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_right 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27516_5_gram42_left : Option (Grid 12) := box27516_5_gram42_leftRows.map Grid.ofRows
private theorem box27516_5_gram42_left_eq : splitChild? row27516Orientation.signs box27516_5_gram28_right 0 0 1 9 (107823326977222) false = box27516_5_gram42_left := by decide +kernel

private def box27516_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram28_right 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27516_5_gram42_right : Option (Grid 12) := box27516_5_gram42_rightRows.map Grid.ofRows
private theorem box27516_5_gram42_right_eq : splitChild? row27516Orientation.signs box27516_5_gram28_right 0 0 1 9 (107823326977222) true = box27516_5_gram42_right := by decide +kernel

private def box27516_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram42_left.bind (run row27516Orientation.signs 30 0x907570627590764075a885a787a560949654859370627691549187418541534140317590549071907194819370627691549143916091509196419031))).map Grid.toRows)
private def box27516_5_gram43_run0 : Option (Grid 12) := box27516_5_gram43_run0Rows.map Grid.ofRows
private theorem box27516_5_gram43_run0_eq : (box27516_5_gram42_left.bind (run row27516Orientation.signs 30 0x907570627590764075a885a787a560949654859370627691549187418541534140317590549071907194819370627691549143916091509196419031)) = box27516_5_gram43_run0 := by decide +kernel

private theorem box27516_5_gram43_run : box27516_5_gram42_left.bind (run row27516Orientation.signs 30 0x907570627590764075a885a787a560949654859370627691549187418541534140317590549071907194819370627691549143916091509196419031) = box27516_5_gram43_run0 :=
  box27516_5_gram43_run0_eq

def box27516_5_gram43 : Tree 12 := .close 30 0x907570627590764075a885a787a560949654859370627691549187418541534140317590549071907194819370627691549143916091509196419031
private theorem box27516_5_gram43_checked : box27516_5_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram43_run (by decide +kernel)

private def box27516_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram42_right.bind (run row27516Orientation.signs 11 0x8790706276406094809187414031819396b143919031))).map Grid.toRows)
private def box27516_5_gram44_run0 : Option (Grid 12) := box27516_5_gram44_run0Rows.map Grid.ofRows
private theorem box27516_5_gram44_run0_eq : (box27516_5_gram42_right.bind (run row27516Orientation.signs 11 0x8790706276406094809187414031819396b143919031)) = box27516_5_gram44_run0 := by decide +kernel

private theorem box27516_5_gram44_run : box27516_5_gram42_right.bind (run row27516Orientation.signs 11 0x8790706276406094809187414031819396b143919031) = box27516_5_gram44_run0 :=
  box27516_5_gram44_run0_eq

private def box27516_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram44_run0 0 0 5 9 (-71941746479944) false).map Grid.toRows)
private def box27516_5_gram44_left : Option (Grid 12) := box27516_5_gram44_leftRows.map Grid.ofRows
private theorem box27516_5_gram44_left_eq : splitChild? row27516Orientation.signs box27516_5_gram44_run0 0 0 5 9 (-71941746479944) false = box27516_5_gram44_left := by decide +kernel

private def box27516_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram44_run0 0 0 5 9 (-71941746479944) true).map Grid.toRows)
private def box27516_5_gram44_right : Option (Grid 12) := box27516_5_gram44_rightRows.map Grid.ofRows
private theorem box27516_5_gram44_right_eq : splitChild? row27516Orientation.signs box27516_5_gram44_run0 0 0 5 9 (-71941746479944) true = box27516_5_gram44_right := by decide +kernel

private def box27516_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram44_left.bind (run row27516Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box27516_5_gram45_run0 : Option (Grid 12) := box27516_5_gram45_run0Rows.map Grid.ofRows
private theorem box27516_5_gram45_run0_eq : (box27516_5_gram44_left.bind (run row27516Orientation.signs 2 0x32102160)) = box27516_5_gram45_run0 := by decide +kernel

private theorem box27516_5_gram45_run : box27516_5_gram44_left.bind (run row27516Orientation.signs 2 0x32102160) = box27516_5_gram45_run0 :=
  box27516_5_gram45_run0_eq

private def box27516_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram45_run0 0 0 1 9 (117641444137511) false).map Grid.toRows)
private def box27516_5_gram45_left : Option (Grid 12) := box27516_5_gram45_leftRows.map Grid.ofRows
private theorem box27516_5_gram45_left_eq : splitChild? row27516Orientation.signs box27516_5_gram45_run0 0 0 1 9 (117641444137511) false = box27516_5_gram45_left := by decide +kernel

private def box27516_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram45_run0 0 0 1 9 (117641444137511) true).map Grid.toRows)
private def box27516_5_gram45_right : Option (Grid 12) := box27516_5_gram45_rightRows.map Grid.ofRows
private theorem box27516_5_gram45_right_eq : splitChild? row27516Orientation.signs box27516_5_gram45_run0 0 0 1 9 (117641444137511) true = box27516_5_gram45_right := by decide +kernel

private def box27516_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram45_left.bind (run row27516Orientation.signs 15 0xa480a47070a8a095a98585938493a0837062769153918091509190317190))).map Grid.toRows)
private def box27516_5_gram46_run0 : Option (Grid 12) := box27516_5_gram46_run0Rows.map Grid.ofRows
private theorem box27516_5_gram46_run0_eq : (box27516_5_gram45_left.bind (run row27516Orientation.signs 15 0xa480a47070a8a095a98585938493a0837062769153918091509190317190)) = box27516_5_gram46_run0 := by decide +kernel

private theorem box27516_5_gram46_run : box27516_5_gram45_left.bind (run row27516Orientation.signs 15 0xa480a47070a8a095a98585938493a0837062769153918091509190317190) = box27516_5_gram46_run0 :=
  box27516_5_gram46_run0_eq

def box27516_5_gram46 : Tree 12 := .close 15 0xa480a47070a8a095a98585938493a0837062769153918091509190317190
private theorem box27516_5_gram46_checked : box27516_5_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram46_run (by decide +kernel)

private def box27516_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram45_right.bind (run row27516Orientation.signs 19 0x60416021216061206094964140316021218082708740823061206094849396b1439180919031))).map Grid.toRows)
private def box27516_5_gram47_run0 : Option (Grid 12) := box27516_5_gram47_run0Rows.map Grid.ofRows
private theorem box27516_5_gram47_run0_eq : (box27516_5_gram45_right.bind (run row27516Orientation.signs 19 0x60416021216061206094964140316021218082708740823061206094849396b1439180919031)) = box27516_5_gram47_run0 := by decide +kernel

private theorem box27516_5_gram47_run : box27516_5_gram45_right.bind (run row27516Orientation.signs 19 0x60416021216061206094964140316021218082708740823061206094849396b1439180919031) = box27516_5_gram47_run0 :=
  box27516_5_gram47_run0_eq

def box27516_5_gram47 : Tree 12 := .close 19 0x60416021216061206094964140316021218082708740823061206094849396b1439180919031
private theorem box27516_5_gram47_checked : box27516_5_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram47_run (by decide +kernel)

def box27516_5_gram45 : Tree 12 := .split 2 0x32102160 1 9 (117641444137511) box27516_5_gram46 box27516_5_gram47
private theorem box27516_5_gram45_checked : box27516_5_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram45_run box27516_5_gram45_left_eq box27516_5_gram45_right_eq box27516_5_gram46_checked box27516_5_gram47_checked

private def box27516_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram44_right.bind (run row27516Orientation.signs 7 0x5490509775a88591503185935391))).map Grid.toRows)
private def box27516_5_gram48_run0 : Option (Grid 12) := box27516_5_gram48_run0Rows.map Grid.ofRows
private theorem box27516_5_gram48_run0_eq : (box27516_5_gram44_right.bind (run row27516Orientation.signs 7 0x5490509775a88591503185935391)) = box27516_5_gram48_run0 := by decide +kernel

private theorem box27516_5_gram48_run : box27516_5_gram44_right.bind (run row27516Orientation.signs 7 0x5490509775a88591503185935391) = box27516_5_gram48_run0 :=
  box27516_5_gram48_run0_eq

private def box27516_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram48_run0 0 0 1 9 (117641444137511) false).map Grid.toRows)
private def box27516_5_gram48_left : Option (Grid 12) := box27516_5_gram48_leftRows.map Grid.ofRows
private theorem box27516_5_gram48_left_eq : splitChild? row27516Orientation.signs box27516_5_gram48_run0 0 0 1 9 (117641444137511) false = box27516_5_gram48_left := by decide +kernel

private def box27516_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram48_run0 0 0 1 9 (117641444137511) true).map Grid.toRows)
private def box27516_5_gram48_right : Option (Grid 12) := box27516_5_gram48_rightRows.map Grid.ofRows
private theorem box27516_5_gram48_right_eq : splitChild? row27516Orientation.signs box27516_5_gram48_run0 0 0 1 9 (117641444137511) true = box27516_5_gram48_right := by decide +kernel

private def box27516_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram48_left.bind (run row27516Orientation.signs 15 0xa08787a5a0957095a9857594859370627691549153918091509190317190))).map Grid.toRows)
private def box27516_5_gram49_run0 : Option (Grid 12) := box27516_5_gram49_run0Rows.map Grid.ofRows
private theorem box27516_5_gram49_run0_eq : (box27516_5_gram48_left.bind (run row27516Orientation.signs 15 0xa08787a5a0957095a9857594859370627691549153918091509190317190)) = box27516_5_gram49_run0 := by decide +kernel

private theorem box27516_5_gram49_run : box27516_5_gram48_left.bind (run row27516Orientation.signs 15 0xa08787a5a0957095a9857594859370627691549153918091509190317190) = box27516_5_gram49_run0 :=
  box27516_5_gram49_run0_eq

def box27516_5_gram49 : Tree 12 := .close 15 0xa08787a5a0957095a9857594859370627691549153918091509190317190
private theorem box27516_5_gram49_checked : box27516_5_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram49_run (by decide +kernel)

private def box27516_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram48_right.bind (run row27516Orientation.signs 11 0xa980a97070a8a095a9858593a0835391809150919031))).map Grid.toRows)
private def box27516_5_gram50_run0 : Option (Grid 12) := box27516_5_gram50_run0Rows.map Grid.ofRows
private theorem box27516_5_gram50_run0_eq : (box27516_5_gram48_right.bind (run row27516Orientation.signs 11 0xa980a97070a8a095a9858593a0835391809150919031)) = box27516_5_gram50_run0 := by decide +kernel

private theorem box27516_5_gram50_run : box27516_5_gram48_right.bind (run row27516Orientation.signs 11 0xa980a97070a8a095a9858593a0835391809150919031) = box27516_5_gram50_run0 :=
  box27516_5_gram50_run0_eq

def box27516_5_gram50 : Tree 12 := .close 11 0xa980a97070a8a095a9858593a0835391809150919031
private theorem box27516_5_gram50_checked : box27516_5_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram50_run (by decide +kernel)

def box27516_5_gram48 : Tree 12 := .split 7 0x5490509775a88591503185935391 1 9 (117641444137511) box27516_5_gram49 box27516_5_gram50
private theorem box27516_5_gram48_checked : box27516_5_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram48_run box27516_5_gram48_left_eq box27516_5_gram48_right_eq box27516_5_gram49_checked box27516_5_gram50_checked

def box27516_5_gram44 : Tree 12 := .split 11 0x8790706276406094809187414031819396b143919031 5 9 (-71941746479944) box27516_5_gram45 box27516_5_gram48
private theorem box27516_5_gram44_checked : box27516_5_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram44_run box27516_5_gram44_left_eq box27516_5_gram44_right_eq box27516_5_gram45_checked box27516_5_gram48_checked

def box27516_5_gram42 : Tree 12 := .split 0 0x0 1 9 (107823326977222) box27516_5_gram43 box27516_5_gram44
private theorem box27516_5_gram42_checked : box27516_5_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram42_run box27516_5_gram42_left_eq box27516_5_gram42_right_eq box27516_5_gram43_checked box27516_5_gram44_checked

def box27516_5_gram28 : Tree 12 := .split 2 0x40314391 5 9 (-82533384928395) box27516_5_gram29 box27516_5_gram42
private theorem box27516_5_gram28_checked : box27516_5_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram28_run box27516_5_gram28_left_eq box27516_5_gram28_right_eq box27516_5_gram29_checked box27516_5_gram42_checked

def box27516_5_gram22 : Tree 12 := .split 0 0x0 1 9 (88187092656645) box27516_5_gram23 box27516_5_gram28
private theorem box27516_5_gram22_checked : box27516_5_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram22_run box27516_5_gram22_left_eq box27516_5_gram22_right_eq box27516_5_gram23_checked box27516_5_gram28_checked

private theorem box27516_5_gram51_run : box27516_5_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram21_right

private def box27516_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_right 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27516_5_gram51_left : Option (Grid 12) := box27516_5_gram51_leftRows.map Grid.ofRows
private theorem box27516_5_gram51_left_eq : splitChild? row27516Orientation.signs box27516_5_gram21_right 0 0 1 9 (88187092656645) false = box27516_5_gram51_left := by decide +kernel

private def box27516_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram21_right 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27516_5_gram51_right : Option (Grid 12) := box27516_5_gram51_rightRows.map Grid.ofRows
private theorem box27516_5_gram51_right_eq : splitChild? row27516Orientation.signs box27516_5_gram21_right 0 0 1 9 (88187092656645) true = box27516_5_gram51_right := by decide +kernel

private def box27516_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram51_left.bind (run row27516Orientation.signs 22 0x50b6b0959065609465b3b0539053659150619651605140319650651063946094659143915091409196419031))).map Grid.toRows)
private def box27516_5_gram52_run0 : Option (Grid 12) := box27516_5_gram52_run0Rows.map Grid.ofRows
private theorem box27516_5_gram52_run0_eq : (box27516_5_gram51_left.bind (run row27516Orientation.signs 22 0x50b6b0959065609465b3b0539053659150619651605140319650651063946094659143915091409196419031)) = box27516_5_gram52_run0 := by decide +kernel

private theorem box27516_5_gram52_run : box27516_5_gram51_left.bind (run row27516Orientation.signs 22 0x50b6b0959065609465b3b0539053659150619651605140319650651063946094659143915091409196419031) = box27516_5_gram52_run0 :=
  box27516_5_gram52_run0_eq

def box27516_5_gram52 : Tree 12 := .close 22 0x50b6b0959065609465b3b0539053659150619651605140319650651063946094659143915091409196419031
private theorem box27516_5_gram52_checked : box27516_5_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram52_run (by decide +kernel)

private def box27516_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram51_right.bind (run row27516Orientation.signs 2 0x81934391))).map Grid.toRows)
private def box27516_5_gram53_run0 : Option (Grid 12) := box27516_5_gram53_run0Rows.map Grid.ofRows
private theorem box27516_5_gram53_run0_eq : (box27516_5_gram51_right.bind (run row27516Orientation.signs 2 0x81934391)) = box27516_5_gram53_run0 := by decide +kernel

private theorem box27516_5_gram53_run : box27516_5_gram51_right.bind (run row27516Orientation.signs 2 0x81934391) = box27516_5_gram53_run0 :=
  box27516_5_gram53_run0_eq

private def box27516_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram53_run0 0 0 5 9 (-40166831134589) false).map Grid.toRows)
private def box27516_5_gram53_left : Option (Grid 12) := box27516_5_gram53_leftRows.map Grid.ofRows
private theorem box27516_5_gram53_left_eq : splitChild? row27516Orientation.signs box27516_5_gram53_run0 0 0 5 9 (-40166831134589) false = box27516_5_gram53_left := by decide +kernel

private def box27516_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram53_run0 0 0 5 9 (-40166831134589) true).map Grid.toRows)
private def box27516_5_gram53_right : Option (Grid 12) := box27516_5_gram53_rightRows.map Grid.ofRows
private theorem box27516_5_gram53_right_eq : splitChild? row27516Orientation.signs box27516_5_gram53_run0 0 0 5 9 (-40166831134589) true = box27516_5_gram53_right := by decide +kernel

private theorem box27516_5_gram54_run : box27516_5_gram53_left.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram53_left :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram53_left

private def box27516_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram53_left 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27516_5_gram54_left : Option (Grid 12) := box27516_5_gram54_leftRows.map Grid.ofRows
private theorem box27516_5_gram54_left_eq : splitChild? row27516Orientation.signs box27516_5_gram53_left 0 0 1 9 (107823326977222) false = box27516_5_gram54_left := by decide +kernel

private def box27516_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram53_left 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27516_5_gram54_right : Option (Grid 12) := box27516_5_gram54_rightRows.map Grid.ofRows
private theorem box27516_5_gram54_right_eq : splitChild? row27516Orientation.signs box27516_5_gram53_left 0 0 1 9 (107823326977222) true = box27516_5_gram54_right := by decide +kernel

private def box27516_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram54_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031))).map Grid.toRows)
private def box27516_5_gram55_run0 : Option (Grid 12) := box27516_5_gram55_run0Rows.map Grid.ofRows
private theorem box27516_5_gram55_run0_eq : (box27516_5_gram54_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031)) = box27516_5_gram55_run0 := by decide +kernel

private theorem box27516_5_gram55_run : box27516_5_gram54_left.bind (run row27516Orientation.signs 13 0x85a787a587418541759054907194819370627691609150919031) = box27516_5_gram55_run0 :=
  box27516_5_gram55_run0_eq

def box27516_5_gram55 : Tree 12 := .close 13 0x85a787a587418541759054907194819370627691609150919031
private theorem box27516_5_gram55_checked : box27516_5_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram55_run (by decide +kernel)

private def box27516_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram54_right.bind (run row27516Orientation.signs 28 0x408787a5706285417590764075a860949654706276915491605187418541403154907190709460948493819396b143918091509140919031))).map Grid.toRows)
private def box27516_5_gram56_run0 : Option (Grid 12) := box27516_5_gram56_run0Rows.map Grid.ofRows
private theorem box27516_5_gram56_run0_eq : (box27516_5_gram54_right.bind (run row27516Orientation.signs 28 0x408787a5706285417590764075a860949654706276915491605187418541403154907190709460948493819396b143918091509140919031)) = box27516_5_gram56_run0 := by decide +kernel

private theorem box27516_5_gram56_run : box27516_5_gram54_right.bind (run row27516Orientation.signs 28 0x408787a5706285417590764075a860949654706276915491605187418541403154907190709460948493819396b143918091509140919031) = box27516_5_gram56_run0 :=
  box27516_5_gram56_run0_eq

def box27516_5_gram56 : Tree 12 := .close 28 0x408787a5706285417590764075a860949654706276915491605187418541403154907190709460948493819396b143918091509140919031
private theorem box27516_5_gram56_checked : box27516_5_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram56_run (by decide +kernel)

def box27516_5_gram54 : Tree 12 := .split 0 0x0 1 9 (107823326977222) box27516_5_gram55 box27516_5_gram56
private theorem box27516_5_gram54_checked : box27516_5_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram54_run box27516_5_gram54_left_eq box27516_5_gram54_right_eq box27516_5_gram55_checked box27516_5_gram56_checked

private def box27516_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram53_right.bind (run row27516Orientation.signs 14 0x956065106094905396b1605153415031549053b9b198b89585935091))).map Grid.toRows)
private def box27516_5_gram57_run0 : Option (Grid 12) := box27516_5_gram57_run0Rows.map Grid.ofRows
private theorem box27516_5_gram57_run0_eq : (box27516_5_gram53_right.bind (run row27516Orientation.signs 14 0x956065106094905396b1605153415031549053b9b198b89585935091)) = box27516_5_gram57_run0 := by decide +kernel

private theorem box27516_5_gram57_run : box27516_5_gram53_right.bind (run row27516Orientation.signs 14 0x956065106094905396b1605153415031549053b9b198b89585935091) = box27516_5_gram57_run0 :=
  box27516_5_gram57_run0_eq

def box27516_5_gram57 : Tree 12 := .close 14 0x956065106094905396b1605153415031549053b9b198b89585935091
private theorem box27516_5_gram57_checked : box27516_5_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram57_run (by decide +kernel)

def box27516_5_gram53 : Tree 12 := .split 2 0x81934391 5 9 (-40166831134589) box27516_5_gram54 box27516_5_gram57
private theorem box27516_5_gram53_checked : box27516_5_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram51_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram53_run box27516_5_gram53_left_eq box27516_5_gram53_right_eq box27516_5_gram54_checked box27516_5_gram57_checked

def box27516_5_gram51 : Tree 12 := .split 0 0x0 1 9 (88187092656645) box27516_5_gram52 box27516_5_gram53
private theorem box27516_5_gram51_checked : box27516_5_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram51_run box27516_5_gram51_left_eq box27516_5_gram51_right_eq box27516_5_gram52_checked box27516_5_gram53_checked

def box27516_5_gram21 : Tree 12 := .split 1 0x7194 5 9 (-61350108031492) box27516_5_gram22 box27516_5_gram51
private theorem box27516_5_gram21_checked : box27516_5_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram21_run box27516_5_gram21_left_eq box27516_5_gram21_right_eq box27516_5_gram22_checked box27516_5_gram51_checked

private def box27516_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_5_gram58_run0 : Option (Grid 12) := box27516_5_gram58_run0Rows.map Grid.ofRows
private theorem box27516_5_gram58_run0_eq : (box27516_5_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_5_gram58_run0 := by decide +kernel

private theorem box27516_5_gram58_run : box27516_5_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_5_gram58_run0 :=
  box27516_5_gram58_run0_eq

private def box27516_5_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram58_run0 0 0 5 9 (-61350108031492) false).map Grid.toRows)
private def box27516_5_gram58_left : Option (Grid 12) := box27516_5_gram58_leftRows.map Grid.ofRows
private theorem box27516_5_gram58_left_eq : splitChild? row27516Orientation.signs box27516_5_gram58_run0 0 0 5 9 (-61350108031492) false = box27516_5_gram58_left := by decide +kernel

private def box27516_5_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram58_run0 0 0 5 9 (-61350108031492) true).map Grid.toRows)
private def box27516_5_gram58_right : Option (Grid 12) := box27516_5_gram58_rightRows.map Grid.ofRows
private theorem box27516_5_gram58_right_eq : splitChild? row27516Orientation.signs box27516_5_gram58_run0 0 0 5 9 (-61350108031492) true = box27516_5_gram58_right := by decide +kernel

private def box27516_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram58_left.bind (run row27516Orientation.signs 1 0x65b9))).map Grid.toRows)
private def box27516_5_gram59_run0 : Option (Grid 12) := box27516_5_gram59_run0Rows.map Grid.ofRows
private theorem box27516_5_gram59_run0_eq : (box27516_5_gram58_left.bind (run row27516Orientation.signs 1 0x65b9)) = box27516_5_gram59_run0 := by decide +kernel

private theorem box27516_5_gram59_run : box27516_5_gram58_left.bind (run row27516Orientation.signs 1 0x65b9) = box27516_5_gram59_run0 :=
  box27516_5_gram59_run0_eq

private def box27516_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram59_run0 0 0 1 9 (153579721492783) false).map Grid.toRows)
private def box27516_5_gram59_left : Option (Grid 12) := box27516_5_gram59_leftRows.map Grid.ofRows
private theorem box27516_5_gram59_left_eq : splitChild? row27516Orientation.signs box27516_5_gram59_run0 0 0 1 9 (153579721492783) false = box27516_5_gram59_left := by decide +kernel

private def box27516_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram59_run0 0 0 1 9 (153579721492783) true).map Grid.toRows)
private def box27516_5_gram59_right : Option (Grid 12) := box27516_5_gram59_rightRows.map Grid.ofRows
private theorem box27516_5_gram59_right_eq : splitChild? row27516Orientation.signs box27516_5_gram59_run0 0 0 1 9 (153579721492783) true = box27516_5_gram59_right := by decide +kernel

private def box27516_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram59_left.bind (run row27516Orientation.signs 31 0x8741602187907190216097406120609470624031602121607640612063946094804343815341803140316021216052106194609481935491439150919031))).map Grid.toRows)
private def box27516_5_gram60_run0 : Option (Grid 12) := box27516_5_gram60_run0Rows.map Grid.ofRows
private theorem box27516_5_gram60_run0_eq : (box27516_5_gram59_left.bind (run row27516Orientation.signs 31 0x8741602187907190216097406120609470624031602121607640612063946094804343815341803140316021216052106194609481935491439150919031)) = box27516_5_gram60_run0 := by decide +kernel

private theorem box27516_5_gram60_run : box27516_5_gram59_left.bind (run row27516Orientation.signs 31 0x8741602187907190216097406120609470624031602121607640612063946094804343815341803140316021216052106194609481935491439150919031) = box27516_5_gram60_run0 :=
  box27516_5_gram60_run0_eq

private def box27516_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram60_run0 0 0 5 9 (-82533384928395) false).map Grid.toRows)
private def box27516_5_gram60_left : Option (Grid 12) := box27516_5_gram60_leftRows.map Grid.ofRows
private theorem box27516_5_gram60_left_eq : splitChild? row27516Orientation.signs box27516_5_gram60_run0 0 0 5 9 (-82533384928395) false = box27516_5_gram60_left := by decide +kernel

private def box27516_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram60_run0 0 0 5 9 (-82533384928395) true).map Grid.toRows)
private def box27516_5_gram60_right : Option (Grid 12) := box27516_5_gram60_rightRows.map Grid.ofRows
private theorem box27516_5_gram60_right_eq : splitChild? row27516Orientation.signs box27516_5_gram60_run0 0 0 5 9 (-82533384928395) true = box27516_5_gram60_right := by decide +kernel

private def box27516_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram60_left.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram61_run0 : Option (Grid 12) := box27516_5_gram61_run0Rows.map Grid.ofRows
private theorem box27516_5_gram61_run0_eq : (box27516_5_gram60_left.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram61_run0 := by decide +kernel

private theorem box27516_5_gram61_run : box27516_5_gram60_left.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram61_run0 :=
  box27516_5_gram61_run0_eq

def box27516_5_gram61 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram61_checked : box27516_5_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram60_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram61_run (by decide +kernel)

private def box27516_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram60_right.bind (run row27516Orientation.signs 32 0x6521213061203210529792b6b295926532656394609465b352b3b261526196319231632121306320612032106394609465b332b1b261963121306320321032b1b2616021213032b1b26121609230321075a8b195859360212160))).map Grid.toRows)
private def box27516_5_gram62_run0 : Option (Grid 12) := box27516_5_gram62_run0Rows.map Grid.ofRows
private theorem box27516_5_gram62_run0_eq : (box27516_5_gram60_right.bind (run row27516Orientation.signs 32 0x6521213061203210529792b6b295926532656394609465b352b3b261526196319231632121306320612032106394609465b332b1b261963121306320321032b1b2616021213032b1b26121609230321075a8b195859360212160)) = box27516_5_gram62_run0 := by decide +kernel

private def box27516_5_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram62_run0.bind (run row27516Orientation.signs 13 0x6521213061203210529792b6b295926532656394609465b352b3))).map Grid.toRows)
private def box27516_5_gram62_run32 : Option (Grid 12) := box27516_5_gram62_run32Rows.map Grid.ofRows
private theorem box27516_5_gram62_run32_eq : (box27516_5_gram62_run0.bind (run row27516Orientation.signs 13 0x6521213061203210529792b6b295926532656394609465b352b3)) = box27516_5_gram62_run32 := by decide +kernel

private theorem box27516_5_gram62_run : box27516_5_gram60_right.bind (run row27516Orientation.signs 45 0x6521213061203210529792b6b295926532656394609465b352b3b261526196319231632121306320612032106394609465b332b1b261963121306320321032b1b2616021213032b1b26121609230321075a8b195859360212160) = box27516_5_gram62_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x6521213061203210529792b6b295926532656394609465b352b3b261526196319231632121306320612032106394609465b332b1b261963121306320321032b1b2616021213032b1b26121609230321075a8b195859360212160 box27516_5_gram62_run0_eq (box27516_5_gram62_run32_eq)

def box27516_5_gram62 : Tree 12 := .close 45 0x6521213061203210529792b6b295926532656394609465b352b3b261526196319231632121306320612032106394609465b332b1b261963121306320321032b1b2616021213032b1b26121609230321075a8b195859360212160
private theorem box27516_5_gram62_checked : box27516_5_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram60_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram62_run (by decide +kernel)

def box27516_5_gram60 : Tree 12 := .split 31 0x8741602187907190216097406120609470624031602121607640612063946094804343815341803140316021216052106194609481935491439150919031 5 9 (-82533384928395) box27516_5_gram61 box27516_5_gram62
private theorem box27516_5_gram60_checked : box27516_5_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram59_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram60_run box27516_5_gram60_left_eq box27516_5_gram60_right_eq box27516_5_gram61_checked box27516_5_gram62_checked

private def box27516_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram59_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_5_gram63_run0 : Option (Grid 12) := box27516_5_gram63_run0Rows.map Grid.ofRows
private theorem box27516_5_gram63_run0_eq : (box27516_5_gram59_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_5_gram63_run0 := by decide +kernel

private theorem box27516_5_gram63_run : box27516_5_gram59_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_5_gram63_run0 :=
  box27516_5_gram63_run0_eq

def box27516_5_gram63 : Tree 12 := .close 1 0x9051
private theorem box27516_5_gram63_checked : box27516_5_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram59_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram63_run (by decide +kernel)

def box27516_5_gram59 : Tree 12 := .split 1 0x65b9 1 9 (153579721492783) box27516_5_gram60 box27516_5_gram63
private theorem box27516_5_gram59_checked : box27516_5_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram58_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram59_run box27516_5_gram59_left_eq box27516_5_gram59_right_eq box27516_5_gram60_checked box27516_5_gram63_checked

private theorem box27516_5_gram64_run : box27516_5_gram58_right.bind (run row27516Orientation.signs 0 0x0) = box27516_5_gram58_right :=
  run_from_zero row27516Orientation.signs 0 box27516_5_gram58_right

private def box27516_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram58_right 0 0 1 9 (166732029938955) false).map Grid.toRows)
private def box27516_5_gram64_left : Option (Grid 12) := box27516_5_gram64_leftRows.map Grid.ofRows
private theorem box27516_5_gram64_left_eq : splitChild? row27516Orientation.signs box27516_5_gram58_right 0 0 1 9 (166732029938955) false = box27516_5_gram64_left := by decide +kernel

private def box27516_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram58_right 0 0 1 9 (166732029938955) true).map Grid.toRows)
private def box27516_5_gram64_right : Option (Grid 12) := box27516_5_gram64_rightRows.map Grid.ofRows
private theorem box27516_5_gram64_right_eq : splitChild? row27516Orientation.signs box27516_5_gram58_right 0 0 1 9 (166732029938955) true = box27516_5_gram64_right := by decide +kernel

private def box27516_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram64_left.bind (run row27516Orientation.signs 12 0x73a887907062764060944031804343816194819343919031))).map Grid.toRows)
private def box27516_5_gram65_run0 : Option (Grid 12) := box27516_5_gram65_run0Rows.map Grid.ofRows
private theorem box27516_5_gram65_run0_eq : (box27516_5_gram64_left.bind (run row27516Orientation.signs 12 0x73a887907062764060944031804343816194819343919031)) = box27516_5_gram65_run0 := by decide +kernel

private theorem box27516_5_gram65_run : box27516_5_gram64_left.bind (run row27516Orientation.signs 12 0x73a887907062764060944031804343816194819343919031) = box27516_5_gram65_run0 :=
  box27516_5_gram65_run0_eq

private def box27516_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram65_run0 0 0 5 9 (-40166831134589) false).map Grid.toRows)
private def box27516_5_gram65_left : Option (Grid 12) := box27516_5_gram65_leftRows.map Grid.ofRows
private theorem box27516_5_gram65_left_eq : splitChild? row27516Orientation.signs box27516_5_gram65_run0 0 0 5 9 (-40166831134589) false = box27516_5_gram65_left := by decide +kernel

private def box27516_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram65_run0 0 0 5 9 (-40166831134589) true).map Grid.toRows)
private def box27516_5_gram65_right : Option (Grid 12) := box27516_5_gram65_rightRows.map Grid.ofRows
private theorem box27516_5_gram65_right_eq : splitChild? row27516Orientation.signs box27516_5_gram65_run0 0 0 5 9 (-40166831134589) true = box27516_5_gram65_right := by decide +kernel

private def box27516_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram65_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_5_gram66_run0 : Option (Grid 12) := box27516_5_gram66_run0Rows.map Grid.ofRows
private theorem box27516_5_gram66_run0_eq : (box27516_5_gram65_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_5_gram66_run0 := by decide +kernel

private theorem box27516_5_gram66_run : box27516_5_gram65_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_5_gram66_run0 :=
  box27516_5_gram66_run0_eq

private def box27516_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram66_run0 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27516_5_gram66_left : Option (Grid 12) := box27516_5_gram66_leftRows.map Grid.ofRows
private theorem box27516_5_gram66_left_eq : splitChild? row27516Orientation.signs box27516_5_gram66_run0 0 0 1 9 (147095795618377) false = box27516_5_gram66_left := by decide +kernel

private def box27516_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram66_run0 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27516_5_gram66_right : Option (Grid 12) := box27516_5_gram66_rightRows.map Grid.ofRows
private theorem box27516_5_gram66_right_eq : splitChild? row27516Orientation.signs box27516_5_gram66_run0 0 0 1 9 (147095795618377) true = box27516_5_gram66_right := by decide +kernel

private def box27516_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram66_left.bind (run row27516Orientation.signs 29 0x87a587907590974075a885a787a57062879075909740764075a86094804370624381874180314031602187902160764060948193804343919031))).map Grid.toRows)
private def box27516_5_gram67_run0 : Option (Grid 12) := box27516_5_gram67_run0Rows.map Grid.ofRows
private theorem box27516_5_gram67_run0_eq : (box27516_5_gram66_left.bind (run row27516Orientation.signs 29 0x87a587907590974075a885a787a57062879075909740764075a86094804370624381874180314031602187902160764060948193804343919031)) = box27516_5_gram67_run0 := by decide +kernel

private theorem box27516_5_gram67_run : box27516_5_gram66_left.bind (run row27516Orientation.signs 29 0x87a587907590974075a885a787a57062879075909740764075a86094804370624381874180314031602187902160764060948193804343919031) = box27516_5_gram67_run0 :=
  box27516_5_gram67_run0_eq

def box27516_5_gram67 : Tree 12 := .close 29 0x87a587907590974075a885a787a57062879075909740764075a86094804370624381874180314031602187902160764060948193804343919031
private theorem box27516_5_gram67_checked : box27516_5_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram67_run (by decide +kernel)

private def box27516_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram66_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031))).map Grid.toRows)
private def box27516_5_gram68_run0 : Option (Grid 12) := box27516_5_gram68_run0Rows.map Grid.ofRows
private theorem box27516_5_gram68_run0_eq : (box27516_5_gram66_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031)) = box27516_5_gram68_run0 := by decide +kernel

private theorem box27516_5_gram68_run : box27516_5_gram66_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031) = box27516_5_gram68_run0 :=
  box27516_5_gram68_run0_eq

def box27516_5_gram68 : Tree 12 := .close 7 0x6120609440818031819396b19031
private theorem box27516_5_gram68_checked : box27516_5_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram68_run (by decide +kernel)

def box27516_5_gram66 : Tree 12 := .split 1 0x8593 1 9 (147095795618377) box27516_5_gram67 box27516_5_gram68
private theorem box27516_5_gram66_checked : box27516_5_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram65_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram66_run box27516_5_gram66_left_eq box27516_5_gram66_right_eq box27516_5_gram67_checked box27516_5_gram68_checked

private def box27516_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram65_right.bind (run row27516Orientation.signs 18 0x75a887a55031509775a887a5a08386b175a8b895859386b985b953b9b895b19585937590))).map Grid.toRows)
private def box27516_5_gram69_run0 : Option (Grid 12) := box27516_5_gram69_run0Rows.map Grid.ofRows
private theorem box27516_5_gram69_run0_eq : (box27516_5_gram65_right.bind (run row27516Orientation.signs 18 0x75a887a55031509775a887a5a08386b175a8b895859386b985b953b9b895b19585937590)) = box27516_5_gram69_run0 := by decide +kernel

private theorem box27516_5_gram69_run : box27516_5_gram65_right.bind (run row27516Orientation.signs 18 0x75a887a55031509775a887a5a08386b175a8b895859386b985b953b9b895b19585937590) = box27516_5_gram69_run0 :=
  box27516_5_gram69_run0_eq

private def box27516_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram69_run0 0 0 1 9 (147095795618377) false).map Grid.toRows)
private def box27516_5_gram69_left : Option (Grid 12) := box27516_5_gram69_leftRows.map Grid.ofRows
private theorem box27516_5_gram69_left_eq : splitChild? row27516Orientation.signs box27516_5_gram69_run0 0 0 1 9 (147095795618377) false = box27516_5_gram69_left := by decide +kernel

private def box27516_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_5_gram69_run0 0 0 1 9 (147095795618377) true).map Grid.toRows)
private def box27516_5_gram69_right : Option (Grid 12) := box27516_5_gram69_rightRows.map Grid.ofRows
private theorem box27516_5_gram69_right_eq : splitChild? row27516Orientation.signs box27516_5_gram69_run0 0 0 1 9 (147095795618377) true = box27516_5_gram69_right := by decide +kernel

private def box27516_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram69_left.bind (run row27516Orientation.signs 29 0x8074849370627681438140518031602187a05490719021607130612070a87395a095a98560948593819380938043869153914391509196819031))).map Grid.toRows)
private def box27516_5_gram70_run0 : Option (Grid 12) := box27516_5_gram70_run0Rows.map Grid.ofRows
private theorem box27516_5_gram70_run0_eq : (box27516_5_gram69_left.bind (run row27516Orientation.signs 29 0x8074849370627681438140518031602187a05490719021607130612070a87395a095a98560948593819380938043869153914391509196819031)) = box27516_5_gram70_run0 := by decide +kernel

private theorem box27516_5_gram70_run : box27516_5_gram69_left.bind (run row27516Orientation.signs 29 0x8074849370627681438140518031602187a05490719021607130612070a87395a095a98560948593819380938043869153914391509196819031) = box27516_5_gram70_run0 :=
  box27516_5_gram70_run0_eq

def box27516_5_gram70 : Tree 12 := .close 29 0x8074849370627681438140518031602187a05490719021607130612070a87395a095a98560948593819380938043869153914391509196819031
private theorem box27516_5_gram70_checked : box27516_5_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box27516_5_gram70_run (by decide +kernel)

private def box27516_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram69_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031))).map Grid.toRows)
private def box27516_5_gram71_run0 : Option (Grid 12) := box27516_5_gram71_run0Rows.map Grid.ofRows
private theorem box27516_5_gram71_run0_eq : (box27516_5_gram69_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031)) = box27516_5_gram71_run0 := by decide +kernel

private theorem box27516_5_gram71_run : box27516_5_gram69_right.bind (run row27516Orientation.signs 7 0x6120609440818031819396b19031) = box27516_5_gram71_run0 :=
  box27516_5_gram71_run0_eq

def box27516_5_gram71 : Tree 12 := .close 7 0x6120609440818031819396b19031
private theorem box27516_5_gram71_checked : box27516_5_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram71_run (by decide +kernel)

def box27516_5_gram69 : Tree 12 := .split 18 0x75a887a55031509775a887a5a08386b175a8b895859386b985b953b9b895b19585937590 1 9 (147095795618377) box27516_5_gram70 box27516_5_gram71
private theorem box27516_5_gram69_checked : box27516_5_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram65_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram69_run box27516_5_gram69_left_eq box27516_5_gram69_right_eq box27516_5_gram70_checked box27516_5_gram71_checked

def box27516_5_gram65 : Tree 12 := .split 12 0x73a887907062764060944031804343816194819343919031 5 9 (-40166831134589) box27516_5_gram66 box27516_5_gram69
private theorem box27516_5_gram65_checked : box27516_5_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram64_left = true :=
  Tree.checkToFrom_split_eq box27516_5_gram65_run box27516_5_gram65_left_eq box27516_5_gram65_right_eq box27516_5_gram66_checked box27516_5_gram69_checked

private def box27516_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_5_gram64_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391))).map Grid.toRows)
private def box27516_5_gram72_run0 : Option (Grid 12) := box27516_5_gram72_run0Rows.map Grid.ofRows
private theorem box27516_5_gram72_run0_eq : (box27516_5_gram64_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391)) = box27516_5_gram72_run0 := by decide +kernel

private theorem box27516_5_gram72_run : box27516_5_gram64_right.bind (run row27516Orientation.signs 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391) = box27516_5_gram72_run0 :=
  box27516_5_gram72_run0_eq

def box27516_5_gram72 : Tree 12 := .close 17 0x321021b632b1b26121606120b21060944081b03180312160b1938193804396b14391
private theorem box27516_5_gram72_checked : box27516_5_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_5_gram72_run (by decide +kernel)

def box27516_5_gram64 : Tree 12 := .split 0 0x0 1 9 (166732029938955) box27516_5_gram65 box27516_5_gram72
private theorem box27516_5_gram64_checked : box27516_5_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram58_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram64_run box27516_5_gram64_left_eq box27516_5_gram64_right_eq box27516_5_gram65_checked box27516_5_gram72_checked

def box27516_5_gram58 : Tree 12 := .split 1 0x96b1 5 9 (-61350108031492) box27516_5_gram59 box27516_5_gram64
private theorem box27516_5_gram58_checked : box27516_5_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram58_run box27516_5_gram58_left_eq box27516_5_gram58_right_eq box27516_5_gram59_checked box27516_5_gram64_checked

def box27516_5_gram20 : Tree 12 := .split 0 0x0 1 9 (127459561297800) box27516_5_gram21 box27516_5_gram58
theorem box27516_5_gram20_checked : box27516_5_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_5_gram20_run box27516_5_gram20_left_eq box27516_5_gram20_right_eq box27516_5_gram21_checked box27516_5_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

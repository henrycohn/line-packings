module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_0_gram653_run : box17503_0_gram581_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram581_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram581_right

private def box17503_0_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram581_right 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram653_left : Option (Grid 11) := box17503_0_gram653_leftRows.map Grid.ofRows
private theorem box17503_0_gram653_left_eq : splitChild? row17503Orientation.signs box17503_0_gram581_right 0 0 1 8 (144368974824377) false = box17503_0_gram653_left := by decide +kernel

private def box17503_0_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram581_right 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram653_right : Option (Grid 11) := box17503_0_gram653_rightRows.map Grid.ofRows
private theorem box17503_0_gram653_right_eq : splitChild? row17503Orientation.signs box17503_0_gram581_right 0 0 1 8 (144368974824377) true = box17503_0_gram653_right := by decide +kernel

private theorem box17503_0_gram654_run : box17503_0_gram653_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram653_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram653_left

private def box17503_0_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram653_left 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram654_left : Option (Grid 11) := box17503_0_gram654_leftRows.map Grid.ofRows
private theorem box17503_0_gram654_left_eq : splitChild? row17503Orientation.signs box17503_0_gram653_left 0 0 1 10 (116609310415177) false = box17503_0_gram654_left := by decide +kernel

private def box17503_0_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram653_left 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram654_right : Option (Grid 11) := box17503_0_gram654_rightRows.map Grid.ofRows
private theorem box17503_0_gram654_right_eq : splitChild? row17503Orientation.signs box17503_0_gram653_left 0 0 1 10 (116609310415177) true = box17503_0_gram654_right := by decide +kernel

private def box17503_0_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram654_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram655_run0 : Option (Grid 11) := box17503_0_gram655_run0Rows.map Grid.ofRows
private theorem box17503_0_gram655_run0_eq : (box17503_0_gram654_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram655_run0 := by decide +kernel

private theorem box17503_0_gram655_run : box17503_0_gram654_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram655_run0 :=
  box17503_0_gram655_run0_eq

def box17503_0_gram655 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram655_checked : box17503_0_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram654_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram655_run (by decide +kernel)

private def box17503_0_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram654_right.bind (run row17503Orientation.signs 6 0x84a1849191a4a98191a4a041))).map Grid.toRows)
private def box17503_0_gram656_run0 : Option (Grid 11) := box17503_0_gram656_run0Rows.map Grid.ofRows
private theorem box17503_0_gram656_run0_eq : (box17503_0_gram654_right.bind (run row17503Orientation.signs 6 0x84a1849191a4a98191a4a041)) = box17503_0_gram656_run0 := by decide +kernel

private theorem box17503_0_gram656_run : box17503_0_gram654_right.bind (run row17503Orientation.signs 6 0x84a1849191a4a98191a4a041) = box17503_0_gram656_run0 :=
  box17503_0_gram656_run0_eq

private def box17503_0_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram656_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram656_left : Option (Grid 11) := box17503_0_gram656_leftRows.map Grid.ofRows
private theorem box17503_0_gram656_left_eq : splitChild? row17503Orientation.signs box17503_0_gram656_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram656_left := by decide +kernel

private def box17503_0_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram656_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram656_right : Option (Grid 11) := box17503_0_gram656_rightRows.map Grid.ofRows
private theorem box17503_0_gram656_right_eq : splitChild? row17503Orientation.signs box17503_0_gram656_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram656_right := by decide +kernel

private def box17503_0_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram656_left.bind (run row17503Orientation.signs 1 0x40a1))).map Grid.toRows)
private def box17503_0_gram657_run0 : Option (Grid 11) := box17503_0_gram657_run0Rows.map Grid.ofRows
private theorem box17503_0_gram657_run0_eq : (box17503_0_gram656_left.bind (run row17503Orientation.signs 1 0x40a1)) = box17503_0_gram657_run0 := by decide +kernel

private theorem box17503_0_gram657_run : box17503_0_gram656_left.bind (run row17503Orientation.signs 1 0x40a1) = box17503_0_gram657_run0 :=
  box17503_0_gram657_run0_eq

private def box17503_0_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram657_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram657_left : Option (Grid 11) := box17503_0_gram657_leftRows.map Grid.ofRows
private theorem box17503_0_gram657_left_eq : splitChild? row17503Orientation.signs box17503_0_gram657_run0 0 0 1 8 (119229662738392) false = box17503_0_gram657_left := by decide +kernel

private def box17503_0_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram657_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram657_right : Option (Grid 11) := box17503_0_gram657_rightRows.map Grid.ofRows
private theorem box17503_0_gram657_right_eq : splitChild? row17503Orientation.signs box17503_0_gram657_run0 0 0 1 8 (119229662738392) true = box17503_0_gram657_right := by decide +kernel

private def box17503_0_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram657_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_0_gram658_run0 : Option (Grid 11) := box17503_0_gram658_run0Rows.map Grid.ofRows
private theorem box17503_0_gram658_run0_eq : (box17503_0_gram657_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_0_gram658_run0 := by decide +kernel

private theorem box17503_0_gram658_run : box17503_0_gram657_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_0_gram658_run0 :=
  box17503_0_gram658_run0_eq

def box17503_0_gram658 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_0_gram658_checked : box17503_0_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram657_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram658_run (by decide +kernel)

private def box17503_0_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram657_right.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a891845183438184a0538053a850a8a381a08140818031))).map Grid.toRows)
private def box17503_0_gram659_run0 : Option (Grid 11) := box17503_0_gram659_run0Rows.map Grid.ofRows
private theorem box17503_0_gram659_run0_eq : (box17503_0_gram657_right.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a891845183438184a0538053a850a8a381a08140818031)) = box17503_0_gram659_run0 := by decide +kernel

private def box17503_0_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram659_run0.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a8918451834381))).map Grid.toRows)
private def box17503_0_gram659_run8 : Option (Grid 11) := box17503_0_gram659_run8Rows.map Grid.ofRows
private theorem box17503_0_gram659_run8_eq : (box17503_0_gram659_run0.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a8918451834381)) = box17503_0_gram659_run8 := by decide +kernel

private def box17503_0_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram659_run8.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285))).map Grid.toRows)
private def box17503_0_gram659_run16 : Option (Grid 11) := box17503_0_gram659_run16Rows.map Grid.ofRows
private theorem box17503_0_gram659_run16_eq : (box17503_0_gram659_run8.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285)) = box17503_0_gram659_run16 := by decide +kernel

private def box17503_0_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram659_run16.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a8))).map Grid.toRows)
private def box17503_0_gram659_run24 : Option (Grid 11) := box17503_0_gram659_run24Rows.map Grid.ofRows
private theorem box17503_0_gram659_run24_eq : (box17503_0_gram659_run16.bind (run row17503Orientation.signs 8 0x312021a44293923132402130321021a8)) = box17503_0_gram659_run24 := by decide +kernel

private theorem box17503_0_gram659_run : box17503_0_gram657_right.bind (run row17503Orientation.signs 32 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a891845183438184a0538053a850a8a381a08140818031) = box17503_0_gram659_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a891845183438184a0538053a850a8a381a08140818031 box17503_0_gram659_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a8918451834381 box17503_0_gram659_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285 box17503_0_gram659_run16_eq (box17503_0_gram659_run24_eq)))

def box17503_0_gram659 : Tree 11 := .close 32 0x312021a44293923132402130321021a84298a2859285403182a042a09580a285903182a09381a25151a891845183438184a0538053a850a8a381a08140818031
private theorem box17503_0_gram659_checked : box17503_0_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram657_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram659_run (by decide +kernel)

def box17503_0_gram657 : Tree 11 := .split 1 0x40a1 1 8 (119229662738392) box17503_0_gram658 box17503_0_gram659
private theorem box17503_0_gram657_checked : box17503_0_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram656_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram657_run box17503_0_gram657_left_eq box17503_0_gram657_right_eq box17503_0_gram658_checked box17503_0_gram659_checked

private def box17503_0_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram656_right.bind (run row17503Orientation.signs 8 0x817387a1a84071a881a787a3a3414031a84043104031439884a0431040a1a081a083a381))).map Grid.toRows)
private def box17503_0_gram660_run0 : Option (Grid 11) := box17503_0_gram660_run0Rows.map Grid.ofRows
private theorem box17503_0_gram660_run0_eq : (box17503_0_gram656_right.bind (run row17503Orientation.signs 8 0x817387a1a84071a881a787a3a3414031a84043104031439884a0431040a1a081a083a381)) = box17503_0_gram660_run0 := by decide +kernel

private def box17503_0_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram660_run0.bind (run row17503Orientation.signs 8 0x817387a1a84071a881a787a3a3414031a8404310))).map Grid.toRows)
private def box17503_0_gram660_run8 : Option (Grid 11) := box17503_0_gram660_run8Rows.map Grid.ofRows
private theorem box17503_0_gram660_run8_eq : (box17503_0_gram660_run0.bind (run row17503Orientation.signs 8 0x817387a1a84071a881a787a3a3414031a8404310)) = box17503_0_gram660_run8 := by decide +kernel

private def box17503_0_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram660_run8.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_0_gram660_run16 : Option (Grid 11) := box17503_0_gram660_run16Rows.map Grid.ofRows
private theorem box17503_0_gram660_run16_eq : (box17503_0_gram660_run8.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_0_gram660_run16 := by decide +kernel

private theorem box17503_0_gram660_run : box17503_0_gram656_right.bind (run row17503Orientation.signs 18 0x817387a1a84071a881a787a3a3414031a84043104031439884a0431040a1a081a083a381) = box17503_0_gram660_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x817387a1a84071a881a787a3a3414031a84043104031439884a0431040a1a081a083a381 box17503_0_gram660_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x817387a1a84071a881a787a3a3414031a8404310 box17503_0_gram660_run8_eq (box17503_0_gram660_run16_eq))

def box17503_0_gram660 : Tree 11 := .close 18 0x817387a1a84071a881a787a3a3414031a84043104031439884a0431040a1a081a083a381
private theorem box17503_0_gram660_checked : box17503_0_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram656_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram660_run (by decide +kernel)

def box17503_0_gram656 : Tree 11 := .split 6 0x84a1849191a4a98191a4a041 8 10 (-12558258973618) box17503_0_gram657 box17503_0_gram660
private theorem box17503_0_gram656_checked : box17503_0_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram656_run box17503_0_gram656_left_eq box17503_0_gram656_right_eq box17503_0_gram657_checked box17503_0_gram660_checked

def box17503_0_gram654 : Tree 11 := .split 0 0x0 1 10 (116609310415177) box17503_0_gram655 box17503_0_gram656
private theorem box17503_0_gram654_checked : box17503_0_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram653_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram654_run box17503_0_gram654_left_eq box17503_0_gram654_right_eq box17503_0_gram655_checked box17503_0_gram656_checked

private def box17503_0_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram653_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_0_gram661_run0 : Option (Grid 11) := box17503_0_gram661_run0Rows.map Grid.ofRows
private theorem box17503_0_gram661_run0_eq : (box17503_0_gram653_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_0_gram661_run0 := by decide +kernel

private theorem box17503_0_gram661_run : box17503_0_gram653_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_0_gram661_run0 :=
  box17503_0_gram661_run0_eq

private def box17503_0_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram661_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram661_left : Option (Grid 11) := box17503_0_gram661_leftRows.map Grid.ofRows
private theorem box17503_0_gram661_left_eq : splitChild? row17503Orientation.signs box17503_0_gram661_run0 0 0 1 10 (116609310415177) false = box17503_0_gram661_left := by decide +kernel

private def box17503_0_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram661_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram661_right : Option (Grid 11) := box17503_0_gram661_rightRows.map Grid.ofRows
private theorem box17503_0_gram661_right_eq : splitChild? row17503Orientation.signs box17503_0_gram661_run0 0 0 1 10 (116609310415177) true = box17503_0_gram661_right := by decide +kernel

private theorem box17503_0_gram662_run : box17503_0_gram661_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram661_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram661_left

private def box17503_0_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram661_left 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram662_left : Option (Grid 11) := box17503_0_gram662_leftRows.map Grid.ofRows
private theorem box17503_0_gram662_left_eq : splitChild? row17503Orientation.signs box17503_0_gram661_left 0 0 8 10 (-12558258973618) false = box17503_0_gram662_left := by decide +kernel

private def box17503_0_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram661_left 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram662_right : Option (Grid 11) := box17503_0_gram662_rightRows.map Grid.ofRows
private theorem box17503_0_gram662_right_eq : splitChild? row17503Orientation.signs box17503_0_gram661_left 0 0 8 10 (-12558258973618) true = box17503_0_gram662_right := by decide +kernel

private theorem box17503_0_gram663_run : box17503_0_gram662_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram662_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram662_left

private def box17503_0_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram662_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram663_left : Option (Grid 11) := box17503_0_gram663_leftRows.map Grid.ofRows
private theorem box17503_0_gram663_left_eq : splitChild? row17503Orientation.signs box17503_0_gram662_left 0 0 1 8 (169508286910362) false = box17503_0_gram663_left := by decide +kernel

private def box17503_0_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram662_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram663_right : Option (Grid 11) := box17503_0_gram663_rightRows.map Grid.ofRows
private theorem box17503_0_gram663_right_eq : splitChild? row17503Orientation.signs box17503_0_gram662_left 0 0 1 8 (169508286910362) true = box17503_0_gram663_right := by decide +kernel

private def box17503_0_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram663_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a25075a850a85187a0877083817387a171a8918487a384a1a3818031))).map Grid.toRows)
private def box17503_0_gram664_run0 : Option (Grid 11) := box17503_0_gram664_run0Rows.map Grid.ofRows
private theorem box17503_0_gram664_run0_eq : (box17503_0_gram663_left.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a25075a850a85187a0877083817387a171a8918487a384a1a3818031)) = box17503_0_gram664_run0 := by decide +kernel

private def box17503_0_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram664_run0.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a25075a850a85187a0877083))).map Grid.toRows)
private def box17503_0_gram664_run8 : Option (Grid 11) := box17503_0_gram664_run8Rows.map Grid.ofRows
private theorem box17503_0_gram664_run8_eq : (box17503_0_gram664_run0.bind (run row17503Orientation.signs 8 0x9276928572859781957182a0a25075a850a85187a0877083)) = box17503_0_gram664_run8 := by decide +kernel

private def box17503_0_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram664_run8.bind (run row17503Orientation.signs 4 0x9276928572859781))).map Grid.toRows)
private def box17503_0_gram664_run16 : Option (Grid 11) := box17503_0_gram664_run16Rows.map Grid.ofRows
private theorem box17503_0_gram664_run16_eq : (box17503_0_gram664_run8.bind (run row17503Orientation.signs 4 0x9276928572859781)) = box17503_0_gram664_run16 := by decide +kernel

private theorem box17503_0_gram664_run : box17503_0_gram663_left.bind (run row17503Orientation.signs 20 0x9276928572859781957182a0a25075a850a85187a0877083817387a171a8918487a384a1a3818031) = box17503_0_gram664_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9276928572859781957182a0a25075a850a85187a0877083817387a171a8918487a384a1a3818031 box17503_0_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9276928572859781957182a0a25075a850a85187a0877083 box17503_0_gram664_run8_eq (box17503_0_gram664_run16_eq))

def box17503_0_gram664 : Tree 11 := .close 20 0x9276928572859781957182a0a25075a850a85187a0877083817387a171a8918487a384a1a3818031
private theorem box17503_0_gram664_checked : box17503_0_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram664_run (by decide +kernel)

private def box17503_0_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram663_right.bind (run row17503Orientation.signs 8 0x9183938191839381a08151a891849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_0_gram665_run0 : Option (Grid 11) := box17503_0_gram665_run0Rows.map Grid.ofRows
private theorem box17503_0_gram665_run0_eq : (box17503_0_gram663_right.bind (run row17503Orientation.signs 8 0x9183938191839381a08151a891849183a08384a1a38184318031)) = box17503_0_gram665_run0 := by decide +kernel

private def box17503_0_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram665_run0.bind (run row17503Orientation.signs 5 0x9183938191839381a081))).map Grid.toRows)
private def box17503_0_gram665_run8 : Option (Grid 11) := box17503_0_gram665_run8Rows.map Grid.ofRows
private theorem box17503_0_gram665_run8_eq : (box17503_0_gram665_run0.bind (run row17503Orientation.signs 5 0x9183938191839381a081)) = box17503_0_gram665_run8 := by decide +kernel

private theorem box17503_0_gram665_run : box17503_0_gram663_right.bind (run row17503Orientation.signs 13 0x9183938191839381a08151a891849183a08384a1a38184318031) = box17503_0_gram665_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9183938191839381a08151a891849183a08384a1a38184318031 box17503_0_gram665_run0_eq (box17503_0_gram665_run8_eq)

private def box17503_0_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram665_run8 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram665_left : Option (Grid 11) := box17503_0_gram665_leftRows.map Grid.ofRows
private theorem box17503_0_gram665_left_eq : splitChild? row17503Orientation.signs box17503_0_gram665_run8 0 0 1 10 (103602928984982) false = box17503_0_gram665_left := by decide +kernel

private def box17503_0_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram665_run8 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram665_right : Option (Grid 11) := box17503_0_gram665_rightRows.map Grid.ofRows
private theorem box17503_0_gram665_right_eq : splitChild? row17503Orientation.signs box17503_0_gram665_run8 0 0 1 10 (103602928984982) true = box17503_0_gram665_right := by decide +kernel

private def box17503_0_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram665_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a851a8918487a375a184a154a1a381a371))).map Grid.toRows)
private def box17503_0_gram666_run0 : Option (Grid 11) := box17503_0_gram666_run0Rows.map Grid.ofRows
private theorem box17503_0_gram666_run0_eq : (box17503_0_gram665_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a851a8918487a375a184a154a1a381a371)) = box17503_0_gram666_run0 := by decide +kernel

private def box17503_0_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram666_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a8))).map Grid.toRows)
private def box17503_0_gram666_run8 : Option (Grid 11) := box17503_0_gram666_run8Rows.map Grid.ofRows
private theorem box17503_0_gram666_run8_eq : (box17503_0_gram666_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a8)) = box17503_0_gram666_run8 := by decide +kernel

private def box17503_0_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram666_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a1))).map Grid.toRows)
private def box17503_0_gram666_run16 : Option (Grid 11) := box17503_0_gram666_run16Rows.map Grid.ofRows
private theorem box17503_0_gram666_run16_eq : (box17503_0_gram666_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a1)) = box17503_0_gram666_run16 := by decide +kernel

private def box17503_0_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram666_run16.bind (run row17503Orientation.signs 7 0xa25121305120a210321021a991a8))).map Grid.toRows)
private def box17503_0_gram666_run24 : Option (Grid 11) := box17503_0_gram666_run24Rows.map Grid.ofRows
private theorem box17503_0_gram666_run24_eq : (box17503_0_gram666_run16.bind (run row17503Orientation.signs 7 0xa25121305120a210321021a991a8)) = box17503_0_gram666_run24 := by decide +kernel

private theorem box17503_0_gram666_run : box17503_0_gram665_left.bind (run row17503Orientation.signs 31 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a851a8918487a375a184a154a1a381a371) = box17503_0_gram666_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a851a8918487a375a184a154a1a381a371 box17503_0_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a8 box17503_0_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a1 box17503_0_gram666_run16_eq (box17503_0_gram666_run24_eq)))

def box17503_0_gram666 : Tree 11 := .close 31 0xa25121305120a210321021a991a850a8a287a087508772969276a97497a187a174a192a17451a2517251a94171a851a8918487a375a184a154a1a381a371
private theorem box17503_0_gram666_checked : box17503_0_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram665_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram666_run (by decide +kernel)

private def box17503_0_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram665_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a94175a851a851a4918487a384a154a1a371))).map Grid.toRows)
private def box17503_0_gram667_run0 : Option (Grid 11) := box17503_0_gram667_run0Rows.map Grid.ofRows
private theorem box17503_0_gram667_run0_eq : (box17503_0_gram665_right.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a94175a851a851a4918487a384a154a1a371)) = box17503_0_gram667_run0 := by decide +kernel

private def box17503_0_gram667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram667_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a941))).map Grid.toRows)
private def box17503_0_gram667_run8 : Option (Grid 11) := box17503_0_gram667_run8Rows.map Grid.ofRows
private theorem box17503_0_gram667_run8_eq : (box17503_0_gram667_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a941)) = box17503_0_gram667_run8 := by decide +kernel

private def box17503_0_gram667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram667_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087))).map Grid.toRows)
private def box17503_0_gram667_run16 : Option (Grid 11) := box17503_0_gram667_run16Rows.map Grid.ofRows
private theorem box17503_0_gram667_run16_eq : (box17503_0_gram667_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087)) = box17503_0_gram667_run16 := by decide +kernel

private def box17503_0_gram667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram667_run16.bind (run row17503Orientation.signs 7 0xa25121305120a210321021a950a8))).map Grid.toRows)
private def box17503_0_gram667_run24 : Option (Grid 11) := box17503_0_gram667_run24Rows.map Grid.ofRows
private theorem box17503_0_gram667_run24_eq : (box17503_0_gram667_run16.bind (run row17503Orientation.signs 7 0xa25121305120a210321021a950a8)) = box17503_0_gram667_run24 := by decide +kernel

private theorem box17503_0_gram667_run : box17503_0_gram665_right.bind (run row17503Orientation.signs 31 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a94175a851a851a4918487a384a154a1a371) = box17503_0_gram667_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a94175a851a851a4918487a384a154a1a371 box17503_0_gram667_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a941 box17503_0_gram667_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087 box17503_0_gram667_run16_eq (box17503_0_gram667_run24_eq)))

def box17503_0_gram667 : Tree 11 := .close 31 0xa25121305120a210321021a950a89276a2857285a97497a174a182a0a087508771a487a175a174a17451a251a94175a851a851a4918487a384a154a1a371
private theorem box17503_0_gram667_checked : box17503_0_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram665_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram667_run (by decide +kernel)

def box17503_0_gram665 : Tree 11 := .split 13 0x9183938191839381a08151a891849183a08384a1a38184318031 1 10 (103602928984982) box17503_0_gram666 box17503_0_gram667
private theorem box17503_0_gram665_checked : box17503_0_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram663_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram665_run box17503_0_gram665_left_eq box17503_0_gram665_right_eq box17503_0_gram666_checked box17503_0_gram667_checked

def box17503_0_gram663 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram664 box17503_0_gram665
private theorem box17503_0_gram663_checked : box17503_0_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram662_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram663_run box17503_0_gram663_left_eq box17503_0_gram663_right_eq box17503_0_gram664_checked box17503_0_gram665_checked

private def box17503_0_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram662_right.bind (run row17503Orientation.signs 6 0xa38784a554a151a775a851a8))).map Grid.toRows)
private def box17503_0_gram668_run0 : Option (Grid 11) := box17503_0_gram668_run0Rows.map Grid.ofRows
private theorem box17503_0_gram668_run0_eq : (box17503_0_gram662_right.bind (run row17503Orientation.signs 6 0xa38784a554a151a775a851a8)) = box17503_0_gram668_run0 := by decide +kernel

private theorem box17503_0_gram668_run : box17503_0_gram662_right.bind (run row17503Orientation.signs 6 0xa38784a554a151a775a851a8) = box17503_0_gram668_run0 :=
  box17503_0_gram668_run0_eq

private def box17503_0_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram668_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram668_left : Option (Grid 11) := box17503_0_gram668_leftRows.map Grid.ofRows
private theorem box17503_0_gram668_left_eq : splitChild? row17503Orientation.signs box17503_0_gram668_run0 0 0 1 8 (169508286910362) false = box17503_0_gram668_left := by decide +kernel

private def box17503_0_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram668_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram668_right : Option (Grid 11) := box17503_0_gram668_rightRows.map Grid.ofRows
private theorem box17503_0_gram668_right_eq : splitChild? row17503Orientation.signs box17503_0_gram668_run0 0 0 1 8 (169508286910362) true = box17503_0_gram668_right := by decide +kernel

private def box17503_0_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram668_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_0_gram669_run0 : Option (Grid 11) := box17503_0_gram669_run0Rows.map Grid.ofRows
private theorem box17503_0_gram669_run0_eq : (box17503_0_gram668_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_0_gram669_run0 := by decide +kernel

private theorem box17503_0_gram669_run : box17503_0_gram668_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_0_gram669_run0 :=
  box17503_0_gram669_run0_eq

def box17503_0_gram669 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_0_gram669_checked : box17503_0_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram669_run (by decide +kernel)

private def box17503_0_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram668_right.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a17481938171a8918487a3918384a1a381))).map Grid.toRows)
private def box17503_0_gram670_run0 : Option (Grid 11) := box17503_0_gram670_run0Rows.map Grid.ofRows
private theorem box17503_0_gram670_run0_eq : (box17503_0_gram668_right.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a17481938171a8918487a3918384a1a381)) = box17503_0_gram670_run0 := by decide +kernel

private def box17503_0_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram670_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a1))).map Grid.toRows)
private def box17503_0_gram670_run8 : Option (Grid 11) := box17503_0_gram670_run8Rows.map Grid.ofRows
private theorem box17503_0_gram670_run8_eq : (box17503_0_gram670_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a1)) = box17503_0_gram670_run8 := by decide +kernel

private def box17503_0_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram670_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a84398))).map Grid.toRows)
private def box17503_0_gram670_run16 : Option (Grid 11) := box17503_0_gram670_run16Rows.map Grid.ofRows
private theorem box17503_0_gram670_run16_eq : (box17503_0_gram670_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a84398)) = box17503_0_gram670_run16 := by decide +kernel

private def box17503_0_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram670_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871))).map Grid.toRows)
private def box17503_0_gram670_run24 : Option (Grid 11) := box17503_0_gram670_run24Rows.map Grid.ofRows
private theorem box17503_0_gram670_run24_eq : (box17503_0_gram670_run16.bind (run row17503Orientation.signs 8 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871)) = box17503_0_gram670_run24 := by decide +kernel

private def box17503_0_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram670_run24.bind (run row17503Orientation.signs 6 0x321032a993a8219772969276))).map Grid.toRows)
private def box17503_0_gram670_run32 : Option (Grid 11) := box17503_0_gram670_run32Rows.map Grid.ofRows
private theorem box17503_0_gram670_run32_eq : (box17503_0_gram670_run24.bind (run row17503Orientation.signs 6 0x321032a993a8219772969276)) = box17503_0_gram670_run32 := by decide +kernel

private theorem box17503_0_gram670_run : box17503_0_gram668_right.bind (run row17503Orientation.signs 38 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a17481938171a8918487a3918384a1a381) = box17503_0_gram670_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a17481938171a8918487a3918384a1a381 box17503_0_gram670_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a1 box17503_0_gram670_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a84398 box17503_0_gram670_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871 box17503_0_gram670_run24_eq (box17503_0_gram670_run32_eq))))

def box17503_0_gram670 : Tree 11 := .close 38 0x321032a993a8219772969276a28597a491a4a983a94374a14381a871a371923182703270723093a871a8439881a7a387a187a9749783708387a174a17481938171a8918487a3918384a1a381
private theorem box17503_0_gram670_checked : box17503_0_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram670_run (by decide +kernel)

def box17503_0_gram668 : Tree 11 := .split 6 0xa38784a554a151a775a851a8 1 8 (169508286910362) box17503_0_gram669 box17503_0_gram670
private theorem box17503_0_gram668_checked : box17503_0_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram662_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram668_run box17503_0_gram668_left_eq box17503_0_gram668_right_eq box17503_0_gram669_checked box17503_0_gram670_checked

def box17503_0_gram662 : Tree 11 := .split 0 0x0 8 10 (-12558258973618) box17503_0_gram663 box17503_0_gram668
private theorem box17503_0_gram662_checked : box17503_0_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram661_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram662_run box17503_0_gram662_left_eq box17503_0_gram662_right_eq box17503_0_gram663_checked box17503_0_gram668_checked

private def box17503_0_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram661_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041))).map Grid.toRows)
private def box17503_0_gram671_run0 : Option (Grid 11) := box17503_0_gram671_run0Rows.map Grid.ofRows
private theorem box17503_0_gram671_run0_eq : (box17503_0_gram661_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041)) = box17503_0_gram671_run0 := by decide +kernel

private theorem box17503_0_gram671_run : box17503_0_gram661_right.bind (run row17503Orientation.signs 4 0x91a451a4a371a041) = box17503_0_gram671_run0 :=
  box17503_0_gram671_run0_eq

private def box17503_0_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram671_run0 0 0 8 10 (-12558258973618) false).map Grid.toRows)
private def box17503_0_gram671_left : Option (Grid 11) := box17503_0_gram671_leftRows.map Grid.ofRows
private theorem box17503_0_gram671_left_eq : splitChild? row17503Orientation.signs box17503_0_gram671_run0 0 0 8 10 (-12558258973618) false = box17503_0_gram671_left := by decide +kernel

private def box17503_0_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram671_run0 0 0 8 10 (-12558258973618) true).map Grid.toRows)
private def box17503_0_gram671_right : Option (Grid 11) := box17503_0_gram671_rightRows.map Grid.ofRows
private theorem box17503_0_gram671_right_eq : splitChild? row17503Orientation.signs box17503_0_gram671_run0 0 0 8 10 (-12558258973618) true = box17503_0_gram671_right := by decide +kernel

private theorem box17503_0_gram672_run : box17503_0_gram671_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram671_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram671_left

private def box17503_0_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram671_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram672_left : Option (Grid 11) := box17503_0_gram672_leftRows.map Grid.ofRows
private theorem box17503_0_gram672_left_eq : splitChild? row17503Orientation.signs box17503_0_gram671_left 0 0 1 8 (169508286910362) false = box17503_0_gram672_left := by decide +kernel

private def box17503_0_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram671_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram672_right : Option (Grid 11) := box17503_0_gram672_rightRows.map Grid.ofRows
private theorem box17503_0_gram672_right_eq : splitChild? row17503Orientation.signs box17503_0_gram671_left 0 0 1 8 (169508286910362) true = box17503_0_gram672_right := by decide +kernel

private def box17503_0_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram672_left.bind (run row17503Orientation.signs 8 0x93814381a08191849183a08384a1a38193818031))).map Grid.toRows)
private def box17503_0_gram673_run0 : Option (Grid 11) := box17503_0_gram673_run0Rows.map Grid.ofRows
private theorem box17503_0_gram673_run0_eq : (box17503_0_gram672_left.bind (run row17503Orientation.signs 8 0x93814381a08191849183a08384a1a38193818031)) = box17503_0_gram673_run0 := by decide +kernel

private def box17503_0_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram673_run0.bind (run row17503Orientation.signs 2 0x93814381))).map Grid.toRows)
private def box17503_0_gram673_run8 : Option (Grid 11) := box17503_0_gram673_run8Rows.map Grid.ofRows
private theorem box17503_0_gram673_run8_eq : (box17503_0_gram673_run0.bind (run row17503Orientation.signs 2 0x93814381)) = box17503_0_gram673_run8 := by decide +kernel

private theorem box17503_0_gram673_run : box17503_0_gram672_left.bind (run row17503Orientation.signs 10 0x93814381a08191849183a08384a1a38193818031) = box17503_0_gram673_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93814381a08191849183a08384a1a38193818031 box17503_0_gram673_run0_eq (box17503_0_gram673_run8_eq)

private def box17503_0_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram673_run8 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram673_left : Option (Grid 11) := box17503_0_gram673_leftRows.map Grid.ofRows
private theorem box17503_0_gram673_left_eq : splitChild? row17503Orientation.signs box17503_0_gram673_run8 0 0 1 10 (129615691845372) false = box17503_0_gram673_left := by decide +kernel

private def box17503_0_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram673_run8 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram673_right : Option (Grid 11) := box17503_0_gram673_rightRows.map Grid.ofRows
private theorem box17503_0_gram673_right_eq : splitChild? row17503Orientation.signs box17503_0_gram673_run8 0 0 1 10 (129615691845372) true = box17503_0_gram673_right := by decide +kernel

private def box17503_0_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram673_left.bind (run row17503Orientation.signs 8 0x92769285728575a19781957182a075a871a8a08787a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram674_run0 : Option (Grid 11) := box17503_0_gram674_run0Rows.map Grid.ofRows
private theorem box17503_0_gram674_run0_eq : (box17503_0_gram673_left.bind (run row17503Orientation.signs 8 0x92769285728575a19781957182a075a871a8a08787a1a25151a8918487a384a1a381a081)) = box17503_0_gram674_run0 := by decide +kernel

private def box17503_0_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram674_run0.bind (run row17503Orientation.signs 8 0x92769285728575a19781957182a075a871a8a087))).map Grid.toRows)
private def box17503_0_gram674_run8 : Option (Grid 11) := box17503_0_gram674_run8Rows.map Grid.ofRows
private theorem box17503_0_gram674_run8_eq : (box17503_0_gram674_run0.bind (run row17503Orientation.signs 8 0x92769285728575a19781957182a075a871a8a087)) = box17503_0_gram674_run8 := by decide +kernel

private def box17503_0_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram674_run8.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_0_gram674_run16 : Option (Grid 11) := box17503_0_gram674_run16Rows.map Grid.ofRows
private theorem box17503_0_gram674_run16_eq : (box17503_0_gram674_run8.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_0_gram674_run16 := by decide +kernel

private theorem box17503_0_gram674_run : box17503_0_gram673_left.bind (run row17503Orientation.signs 18 0x92769285728575a19781957182a075a871a8a08787a1a25151a8918487a384a1a381a081) = box17503_0_gram674_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92769285728575a19781957182a075a871a8a08787a1a25151a8918487a384a1a381a081 box17503_0_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92769285728575a19781957182a075a871a8a087 box17503_0_gram674_run8_eq (box17503_0_gram674_run16_eq))

def box17503_0_gram674 : Tree 11 := .close 18 0x92769285728575a19781957182a075a871a8a08787a1a25151a8918487a384a1a381a081
private theorem box17503_0_gram674_checked : box17503_0_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram673_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram674_run (by decide +kernel)

private def box17503_0_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram673_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8439851a4918484a140a1a381a371a041))).map Grid.toRows)
private def box17503_0_gram675_run0 : Option (Grid 11) := box17503_0_gram675_run0Rows.map Grid.ofRows
private theorem box17503_0_gram675_run0_eq : (box17503_0_gram673_right.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8439851a4918484a140a1a381a371a041)) = box17503_0_gram675_run0 := by decide +kernel

private def box17503_0_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram675_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8))).map Grid.toRows)
private def box17503_0_gram675_run8 : Option (Grid 11) := box17503_0_gram675_run8Rows.map Grid.ofRows
private theorem box17503_0_gram675_run8_eq : (box17503_0_gram675_run0.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8)) = box17503_0_gram675_run8 := by decide +kernel

private def box17503_0_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram675_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a941))).map Grid.toRows)
private def box17503_0_gram675_run16 : Option (Grid 11) := box17503_0_gram675_run16Rows.map Grid.ofRows
private theorem box17503_0_gram675_run16_eq : (box17503_0_gram675_run8.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a941)) = box17503_0_gram675_run16 := by decide +kernel

private def box17503_0_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram675_run16.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298))).map Grid.toRows)
private def box17503_0_gram675_run24 : Option (Grid 11) := box17503_0_gram675_run24Rows.map Grid.ofRows
private theorem box17503_0_gram675_run24_eq : (box17503_0_gram675_run16.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298)) = box17503_0_gram675_run24 := by decide +kernel

private def box17503_0_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram675_run24.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a8))).map Grid.toRows)
private def box17503_0_gram675_run32 : Option (Grid 11) := box17503_0_gram675_run32Rows.map Grid.ofRows
private theorem box17503_0_gram675_run32_eq : (box17503_0_gram675_run24.bind (run row17503Orientation.signs 8 0x321021a43294429342a121a0324093a892a8)) = box17503_0_gram675_run32 := by decide +kernel

private def box17503_0_gram675_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram675_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_0_gram675_run40 : Option (Grid 11) := box17503_0_gram675_run40Rows.map Grid.ofRows
private theorem box17503_0_gram675_run40_eq : (box17503_0_gram675_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_0_gram675_run40 := by decide +kernel

private theorem box17503_0_gram675_run : box17503_0_gram673_right.bind (run row17503Orientation.signs 41 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8439851a4918484a140a1a381a371a041) = box17503_0_gram675_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8439851a4918484a140a1a381a371a041 box17503_0_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8 box17503_0_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a941 box17503_0_gram675_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298 box17503_0_gram675_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43294429342a121a0324093a892a8 box17503_0_gram675_run32_eq (box17503_0_gram675_run40_eq)))))

def box17503_0_gram675 : Tree 11 := .close 41 0x321021a43294429342a121a0324093a892a84298a2859243a982a94182a032404298a285918392a182a042a093a8a285a94182a0a285918382a093a8a251a94151a8439851a4918484a140a1a381a371a041
private theorem box17503_0_gram675_checked : box17503_0_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram673_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram675_run (by decide +kernel)

def box17503_0_gram673 : Tree 11 := .split 10 0x93814381a08191849183a08384a1a38193818031 1 10 (129615691845372) box17503_0_gram674 box17503_0_gram675
private theorem box17503_0_gram673_checked : box17503_0_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram672_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram673_run box17503_0_gram673_left_eq box17503_0_gram673_right_eq box17503_0_gram674_checked box17503_0_gram675_checked

private def box17503_0_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram672_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381438151a8918384a184318031))).map Grid.toRows)
private def box17503_0_gram676_run0 : Option (Grid 11) := box17503_0_gram676_run0Rows.map Grid.ofRows
private theorem box17503_0_gram676_run0_eq : (box17503_0_gram672_right.bind (run row17503Orientation.signs 8 0x918393819183938191839381438151a8918384a184318031)) = box17503_0_gram676_run0 := by decide +kernel

private def box17503_0_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram676_run0.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_0_gram676_run8 : Option (Grid 11) := box17503_0_gram676_run8Rows.map Grid.ofRows
private theorem box17503_0_gram676_run8_eq : (box17503_0_gram676_run0.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_0_gram676_run8 := by decide +kernel

private theorem box17503_0_gram676_run : box17503_0_gram672_right.bind (run row17503Orientation.signs 12 0x918393819183938191839381438151a8918384a184318031) = box17503_0_gram676_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393819183938191839381438151a8918384a184318031 box17503_0_gram676_run0_eq (box17503_0_gram676_run8_eq)

private def box17503_0_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram676_run8 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram676_left : Option (Grid 11) := box17503_0_gram676_leftRows.map Grid.ofRows
private theorem box17503_0_gram676_left_eq : splitChild? row17503Orientation.signs box17503_0_gram676_run8 0 0 1 10 (129615691845372) false = box17503_0_gram676_left := by decide +kernel

private def box17503_0_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram676_run8 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram676_right : Option (Grid 11) := box17503_0_gram676_rightRows.map Grid.ofRows
private theorem box17503_0_gram676_right_eq : splitChild? row17503Orientation.signs box17503_0_gram676_run8 0 0 1 10 (129615691845372) true = box17503_0_gram676_right := by decide +kernel

private def box17503_0_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram676_left.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451a251a94151a8918484a154a1a381a371))).map Grid.toRows)
private def box17503_0_gram677_run0 : Option (Grid 11) := box17503_0_gram677_run0Rows.map Grid.ofRows
private theorem box17503_0_gram677_run0_eq : (box17503_0_gram676_left.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451a251a94151a8918484a154a1a381a371)) = box17503_0_gram677_run0 := by decide +kernel

private def box17503_0_gram677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run0.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451))).map Grid.toRows)
private def box17503_0_gram677_run8 : Option (Grid 11) := box17503_0_gram677_run8Rows.map Grid.ofRows
private theorem box17503_0_gram677_run8_eq : (box17503_0_gram677_run0.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451)) = box17503_0_gram677_run8 := by decide +kernel

private def box17503_0_gram677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run8.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a8))).map Grid.toRows)
private def box17503_0_gram677_run16 : Option (Grid 11) := box17503_0_gram677_run16Rows.map Grid.ofRows
private theorem box17503_0_gram677_run16_eq : (box17503_0_gram677_run8.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a8)) = box17503_0_gram677_run16 := by decide +kernel

private def box17503_0_gram677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run16.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183))).map Grid.toRows)
private def box17503_0_gram677_run24 : Option (Grid 11) := box17503_0_gram677_run24Rows.map Grid.ofRows
private theorem box17503_0_gram677_run24_eq : (box17503_0_gram677_run16.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183)) = box17503_0_gram677_run24 := by decide +kernel

private def box17503_0_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run24.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8))).map Grid.toRows)
private def box17503_0_gram677_run32 : Option (Grid 11) := box17503_0_gram677_run32Rows.map Grid.ofRows
private theorem box17503_0_gram677_run32_eq : (box17503_0_gram677_run24.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8)) = box17503_0_gram677_run32 := by decide +kernel

private def box17503_0_gram677_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run32.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a84296))).map Grid.toRows)
private def box17503_0_gram677_run40 : Option (Grid 11) := box17503_0_gram677_run40Rows.map Grid.ofRows
private theorem box17503_0_gram677_run40_eq : (box17503_0_gram677_run32.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a84296)) = box17503_0_gram677_run40 := by decide +kernel

private def box17503_0_gram677_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run40.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193))).map Grid.toRows)
private def box17503_0_gram677_run48 : Option (Grid 11) := box17503_0_gram677_run48Rows.map Grid.ofRows
private theorem box17503_0_gram677_run48_eq : (box17503_0_gram677_run40.bind (run row17503Orientation.signs 8 0x43929372976292a142a1a271a25172512130321091a87296429692762193)) = box17503_0_gram677_run48 := by decide +kernel

private def box17503_0_gram677_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram677_run48.bind (run row17503Orientation.signs 7 0x43929372976292a142a1a271a251))).map Grid.toRows)
private def box17503_0_gram677_run56 : Option (Grid 11) := box17503_0_gram677_run56Rows.map Grid.ofRows
private theorem box17503_0_gram677_run56_eq : (box17503_0_gram677_run48.bind (run row17503Orientation.signs 7 0x43929372976292a142a1a271a251)) = box17503_0_gram677_run56 := by decide +kernel

private theorem box17503_0_gram677_run : box17503_0_gram676_left.bind (run row17503Orientation.signs 63 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451a251a94151a8918484a154a1a381a371) = box17503_0_gram677_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451a251a94151a8918484a154a1a381a371 box17503_0_gram677_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451 box17503_0_gram677_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a8 box17503_0_gram677_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183 box17503_0_gram677_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8 box17503_0_gram677_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a84296 box17503_0_gram677_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x43929372976292a142a1a271a25172512130321091a87296429692762193 box17503_0_gram677_run48_eq (box17503_0_gram677_run56_eq)))))))

def box17503_0_gram677 : Tree 11 := .close 63 0x43929372976292a142a1a271a25172512130321091a87296429692762193924392a1a941324097a893a891a842969276918392a140a1a94197a893a891a8a0879183a941703193a864a797839183708387a174a1a37172514251a94193a887a571a4918375a174a154a193817451a251a94151a8918484a154a1a381a371
private theorem box17503_0_gram677_checked : box17503_0_gram677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram676_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram677_run (by decide +kernel)

private def box17503_0_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram676_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a941918354a193a851a891a451a4a381a371a941))).map Grid.toRows)
private def box17503_0_gram678_run0 : Option (Grid 11) := box17503_0_gram678_run0Rows.map Grid.ofRows
private theorem box17503_0_gram678_run0_eq : (box17503_0_gram676_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a941918354a193a851a891a451a4a381a371a941)) = box17503_0_gram678_run0 := by decide +kernel

private def box17503_0_gram678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram678_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a9419183))).map Grid.toRows)
private def box17503_0_gram678_run8 : Option (Grid 11) := box17503_0_gram678_run8Rows.map Grid.ofRows
private theorem box17503_0_gram678_run8_eq : (box17503_0_gram678_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a9419183)) = box17503_0_gram678_run8 := by decide +kernel

private def box17503_0_gram678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram678_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a49183))).map Grid.toRows)
private def box17503_0_gram678_run16 : Option (Grid 11) := box17503_0_gram678_run16Rows.map Grid.ofRows
private theorem box17503_0_gram678_run16_eq : (box17503_0_gram678_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a8918375a1a371a94193a875a471a49183)) = box17503_0_gram678_run16 := by decide +kernel

private def box17503_0_gram678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram678_run16.bind (run row17503Orientation.signs 4 0x93a89183a94193a8))).map Grid.toRows)
private def box17503_0_gram678_run24 : Option (Grid 11) := box17503_0_gram678_run24Rows.map Grid.ofRows
private theorem box17503_0_gram678_run24_eq : (box17503_0_gram678_run16.bind (run row17503Orientation.signs 4 0x93a89183a94193a8)) = box17503_0_gram678_run24 := by decide +kernel

private theorem box17503_0_gram678_run : box17503_0_gram676_right.bind (run row17503Orientation.signs 28 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a941918354a193a851a891a451a4a381a371a941) = box17503_0_gram678_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a941918354a193a851a891a451a4a381a371a941 box17503_0_gram678_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a9419183 box17503_0_gram678_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a89183a94193a8918375a1a371a94193a875a471a49183 box17503_0_gram678_run16_eq (box17503_0_gram678_run24_eq)))

private def box17503_0_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram678_run24 0 0 8 10 (-25564640403813) false).map Grid.toRows)
private def box17503_0_gram678_left : Option (Grid 11) := box17503_0_gram678_leftRows.map Grid.ofRows
private theorem box17503_0_gram678_left_eq : splitChild? row17503Orientation.signs box17503_0_gram678_run24 0 0 8 10 (-25564640403813) false = box17503_0_gram678_left := by decide +kernel

private def box17503_0_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram678_run24 0 0 8 10 (-25564640403813) true).map Grid.toRows)
private def box17503_0_gram678_right : Option (Grid 11) := box17503_0_gram678_rightRows.map Grid.ofRows
private theorem box17503_0_gram678_right_eq : splitChild? row17503Orientation.signs box17503_0_gram678_run24 0 0 8 10 (-25564640403813) true = box17503_0_gram678_right := by decide +kernel

private def box17503_0_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram678_left.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a9859183954375a154a1a251a94193a853a851a8a381))).map Grid.toRows)
private def box17503_0_gram679_run0 : Option (Grid 11) := box17503_0_gram679_run0Rows.map Grid.ofRows
private theorem box17503_0_gram679_run0_eq : (box17503_0_gram678_left.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a9859183954375a154a1a251a94193a853a851a8a381)) = box17503_0_gram679_run0 := by decide +kernel

private def box17503_0_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_run0.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a98591839543))).map Grid.toRows)
private def box17503_0_gram679_run8 : Option (Grid 11) := box17503_0_gram679_run8Rows.map Grid.ofRows
private theorem box17503_0_gram679_run8_eq : (box17503_0_gram679_run0.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a98591839543)) = box17503_0_gram679_run8 := by decide +kernel

private def box17503_0_gram679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_run8.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a1))).map Grid.toRows)
private def box17503_0_gram679_run16 : Option (Grid 11) := box17503_0_gram679_run16Rows.map Grid.ofRows
private theorem box17503_0_gram679_run16_eq : (box17503_0_gram679_run8.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a1)) = box17503_0_gram679_run16 := by decide +kernel

private def box17503_0_gram679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_run16.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8))).map Grid.toRows)
private def box17503_0_gram679_run24 : Option (Grid 11) := box17503_0_gram679_run24Rows.map Grid.ofRows
private theorem box17503_0_gram679_run24_eq : (box17503_0_gram679_run16.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8)) = box17503_0_gram679_run24 := by decide +kernel

private def box17503_0_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_run24.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a87296))).map Grid.toRows)
private def box17503_0_gram679_run32 : Option (Grid 11) := box17503_0_gram679_run32Rows.map Grid.ofRows
private theorem box17503_0_gram679_run32_eq : (box17503_0_gram679_run24.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a94172969183927193a87296927197a87296)) = box17503_0_gram679_run32 := by decide +kernel

private def box17503_0_gram679_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_run32.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a941))).map Grid.toRows)
private def box17503_0_gram679_run40 : Option (Grid 11) := box17503_0_gram679_run40Rows.map Grid.ofRows
private theorem box17503_0_gram679_run40_eq : (box17503_0_gram679_run32.bind (run row17503Orientation.signs 8 0x93a872969276927197a872969271a941)) = box17503_0_gram679_run40 := by decide +kernel

private theorem box17503_0_gram679_run : box17503_0_gram678_left.bind (run row17503Orientation.signs 48 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a9859183954375a154a1a251a94193a853a851a8a381) = box17503_0_gram679_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a9859183954375a154a1a251a94193a853a851a8a381 box17503_0_gram679_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a98591839543 box17503_0_gram679_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a1 box17503_0_gram679_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8 box17503_0_gram679_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x93a872969276927197a872969271a94172969183927193a87296927197a87296 box17503_0_gram679_run32_eq (box17503_0_gram679_run40_eq)))))

private def box17503_0_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram679_run40 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram679_left : Option (Grid 11) := box17503_0_gram679_leftRows.map Grid.ofRows
private theorem box17503_0_gram679_left_eq : splitChild? row17503Orientation.signs box17503_0_gram679_run40 0 0 1 8 (182077942953354) false = box17503_0_gram679_left := by decide +kernel

private def box17503_0_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram679_run40 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram679_right : Option (Grid 11) := box17503_0_gram679_rightRows.map Grid.ofRows
private theorem box17503_0_gram679_right_eq : splitChild? row17503Orientation.signs box17503_0_gram679_run40 0 0 1 8 (182077942953354) true = box17503_0_gram679_right := by decide +kernel

private def box17503_0_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_left.bind (run row17503Orientation.signs 8 0x729172512130321097a875a851a821977296329491848493924387a184a14381))).map Grid.toRows)
private def box17503_0_gram680_run0 : Option (Grid 11) := box17503_0_gram680_run0Rows.map Grid.ofRows
private theorem box17503_0_gram680_run0_eq : (box17503_0_gram679_left.bind (run row17503Orientation.signs 8 0x729172512130321097a875a851a821977296329491848493924387a184a14381)) = box17503_0_gram680_run0 := by decide +kernel

private def box17503_0_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram680_run0.bind (run row17503Orientation.signs 8 0x729172512130321097a875a851a82197))).map Grid.toRows)
private def box17503_0_gram680_run8 : Option (Grid 11) := box17503_0_gram680_run8Rows.map Grid.ofRows
private theorem box17503_0_gram680_run8_eq : (box17503_0_gram680_run0.bind (run row17503Orientation.signs 8 0x729172512130321097a875a851a82197)) = box17503_0_gram680_run8 := by decide +kernel

private theorem box17503_0_gram680_run : box17503_0_gram679_left.bind (run row17503Orientation.signs 16 0x729172512130321097a875a851a821977296329491848493924387a184a14381) = box17503_0_gram680_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x729172512130321097a875a851a821977296329491848493924387a184a14381 box17503_0_gram680_run0_eq (box17503_0_gram680_run8_eq)

def box17503_0_gram680 : Tree 11 := .close 16 0x729172512130321097a875a851a821977296329491848493924387a184a14381
private theorem box17503_0_gram680_checked : box17503_0_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram679_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram680_run (by decide +kernel)

private def box17503_0_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram679_right.bind (run row17503Orientation.signs 8 0x304143808430431040988493905284a150a140a14381a08192718031))).map Grid.toRows)
private def box17503_0_gram681_run0 : Option (Grid 11) := box17503_0_gram681_run0Rows.map Grid.ofRows
private theorem box17503_0_gram681_run0_eq : (box17503_0_gram679_right.bind (run row17503Orientation.signs 8 0x304143808430431040988493905284a150a140a14381a08192718031)) = box17503_0_gram681_run0 := by decide +kernel

private def box17503_0_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram681_run0.bind (run row17503Orientation.signs 6 0x304143808430431040988493))).map Grid.toRows)
private def box17503_0_gram681_run8 : Option (Grid 11) := box17503_0_gram681_run8Rows.map Grid.ofRows
private theorem box17503_0_gram681_run8_eq : (box17503_0_gram681_run0.bind (run row17503Orientation.signs 6 0x304143808430431040988493)) = box17503_0_gram681_run8 := by decide +kernel

private theorem box17503_0_gram681_run : box17503_0_gram679_right.bind (run row17503Orientation.signs 14 0x304143808430431040988493905284a150a140a14381a08192718031) = box17503_0_gram681_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x304143808430431040988493905284a150a140a14381a08192718031 box17503_0_gram681_run0_eq (box17503_0_gram681_run8_eq)

def box17503_0_gram681 : Tree 11 := .close 14 0x304143808430431040988493905284a150a140a14381a08192718031
private theorem box17503_0_gram681_checked : box17503_0_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram679_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram681_run (by decide +kernel)

def box17503_0_gram679 : Tree 11 := .split 48 0x93a872969276927197a872969271a94172969183927193a87296927197a872969271a94197a8729642769183927193a8729692a1a941903197a891a4918387a172514251a94193a887a5a9859183954375a154a1a251a94193a853a851a8a381 1 8 (182077942953354) box17503_0_gram680 box17503_0_gram681
private theorem box17503_0_gram679_checked : box17503_0_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram679_run box17503_0_gram679_left_eq box17503_0_gram679_right_eq box17503_0_gram680_checked box17503_0_gram681_checked

private def box17503_0_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram678_right.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251a94193a891a851a887a59183a381a941))).map Grid.toRows)
private def box17503_0_gram682_run0 : Option (Grid 11) := box17503_0_gram682_run0Rows.map Grid.ofRows
private theorem box17503_0_gram682_run0_eq : (box17503_0_gram678_right.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251a94193a891a851a887a59183a381a941)) = box17503_0_gram682_run0 := by decide +kernel

private def box17503_0_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram682_run0.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251))).map Grid.toRows)
private def box17503_0_gram682_run8 : Option (Grid 11) := box17503_0_gram682_run8Rows.map Grid.ofRows
private theorem box17503_0_gram682_run8_eq : (box17503_0_gram682_run0.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251)) = box17503_0_gram682_run8 := by decide +kernel

private def box17503_0_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram682_run8.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a1))).map Grid.toRows)
private def box17503_0_gram682_run16 : Option (Grid 11) := box17503_0_gram682_run16Rows.map Grid.ofRows
private theorem box17503_0_gram682_run16_eq : (box17503_0_gram682_run8.bind (run row17503Orientation.signs 8 0xa9323291a25193212130321032a993a891a821977296927692a1)) = box17503_0_gram682_run16 := by decide +kernel

private def box17503_0_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram682_run16.bind (run row17503Orientation.signs 5 0xa9323291a25193212130))).map Grid.toRows)
private def box17503_0_gram682_run24 : Option (Grid 11) := box17503_0_gram682_run24Rows.map Grid.ofRows
private theorem box17503_0_gram682_run24_eq : (box17503_0_gram682_run16.bind (run row17503Orientation.signs 5 0xa9323291a25193212130)) = box17503_0_gram682_run24 := by decide +kernel

private theorem box17503_0_gram682_run : box17503_0_gram678_right.bind (run row17503Orientation.signs 29 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251a94193a891a851a887a59183a381a941) = box17503_0_gram682_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251a94193a891a851a887a59183a381a941 box17503_0_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251 box17503_0_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa9323291a25193212130321032a993a891a821977296927692a1 box17503_0_gram682_run16_eq (box17503_0_gram682_run24_eq)))

def box17503_0_gram682 : Tree 11 := .close 29 0xa9323291a25193212130321032a993a891a821977296927692a17251a94197a891a8918387a175a1a251a94193a891a851a887a59183a381a941
private theorem box17503_0_gram682_checked : box17503_0_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram678_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram682_run (by decide +kernel)

def box17503_0_gram678 : Tree 11 := .split 28 0x93a89183a94193a8918375a1a371a94193a875a471a4918374a1a37193a871a474a17451a941918354a193a851a891a451a4a381a371a941 8 10 (-25564640403813) box17503_0_gram679 box17503_0_gram682
private theorem box17503_0_gram678_checked : box17503_0_gram678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram676_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram678_run box17503_0_gram678_left_eq box17503_0_gram678_right_eq box17503_0_gram679_checked box17503_0_gram682_checked

def box17503_0_gram676 : Tree 11 := .split 12 0x918393819183938191839381438151a8918384a184318031 1 10 (129615691845372) box17503_0_gram677 box17503_0_gram678
private theorem box17503_0_gram676_checked : box17503_0_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram672_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram676_run box17503_0_gram676_left_eq box17503_0_gram676_right_eq box17503_0_gram677_checked box17503_0_gram678_checked

def box17503_0_gram672 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram673 box17503_0_gram676
private theorem box17503_0_gram672_checked : box17503_0_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram671_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram672_run box17503_0_gram672_left_eq box17503_0_gram672_right_eq box17503_0_gram673_checked box17503_0_gram676_checked

private def box17503_0_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram671_right.bind (run row17503Orientation.signs 7 0x84a184a554a151a8a285a083a381))).map Grid.toRows)
private def box17503_0_gram683_run0 : Option (Grid 11) := box17503_0_gram683_run0Rows.map Grid.ofRows
private theorem box17503_0_gram683_run0_eq : (box17503_0_gram671_right.bind (run row17503Orientation.signs 7 0x84a184a554a151a8a285a083a381)) = box17503_0_gram683_run0 := by decide +kernel

private theorem box17503_0_gram683_run : box17503_0_gram671_right.bind (run row17503Orientation.signs 7 0x84a184a554a151a8a285a083a381) = box17503_0_gram683_run0 :=
  box17503_0_gram683_run0_eq

private def box17503_0_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram683_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram683_left : Option (Grid 11) := box17503_0_gram683_leftRows.map Grid.ofRows
private theorem box17503_0_gram683_left_eq : splitChild? row17503Orientation.signs box17503_0_gram683_run0 0 0 1 8 (169508286910362) false = box17503_0_gram683_left := by decide +kernel

private def box17503_0_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram683_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram683_right : Option (Grid 11) := box17503_0_gram683_rightRows.map Grid.ofRows
private theorem box17503_0_gram683_right_eq : splitChild? row17503Orientation.signs box17503_0_gram683_run0 0 0 1 8 (169508286910362) true = box17503_0_gram683_right := by decide +kernel

private def box17503_0_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram683_left.bind (run row17503Orientation.signs 8 0x87a39381a341439891849183938184a091844031439884a090314031439884a193814381a0818031))).map Grid.toRows)
private def box17503_0_gram684_run0 : Option (Grid 11) := box17503_0_gram684_run0Rows.map Grid.ofRows
private theorem box17503_0_gram684_run0_eq : (box17503_0_gram683_left.bind (run row17503Orientation.signs 8 0x87a39381a341439891849183938184a091844031439884a090314031439884a193814381a0818031)) = box17503_0_gram684_run0 := by decide +kernel

private def box17503_0_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram684_run0.bind (run row17503Orientation.signs 8 0x87a39381a341439891849183938184a091844031439884a0))).map Grid.toRows)
private def box17503_0_gram684_run8 : Option (Grid 11) := box17503_0_gram684_run8Rows.map Grid.ofRows
private theorem box17503_0_gram684_run8_eq : (box17503_0_gram684_run0.bind (run row17503Orientation.signs 8 0x87a39381a341439891849183938184a091844031439884a0)) = box17503_0_gram684_run8 := by decide +kernel

private def box17503_0_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram684_run8.bind (run row17503Orientation.signs 4 0x87a39381a3414398))).map Grid.toRows)
private def box17503_0_gram684_run16 : Option (Grid 11) := box17503_0_gram684_run16Rows.map Grid.ofRows
private theorem box17503_0_gram684_run16_eq : (box17503_0_gram684_run8.bind (run row17503Orientation.signs 4 0x87a39381a3414398)) = box17503_0_gram684_run16 := by decide +kernel

private theorem box17503_0_gram684_run : box17503_0_gram683_left.bind (run row17503Orientation.signs 20 0x87a39381a341439891849183938184a091844031439884a090314031439884a193814381a0818031) = box17503_0_gram684_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x87a39381a341439891849183938184a091844031439884a090314031439884a193814381a0818031 box17503_0_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x87a39381a341439891849183938184a091844031439884a0 box17503_0_gram684_run8_eq (box17503_0_gram684_run16_eq))

private def box17503_0_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram684_run16 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram684_left : Option (Grid 11) := box17503_0_gram684_leftRows.map Grid.ofRows
private theorem box17503_0_gram684_left_eq : splitChild? row17503Orientation.signs box17503_0_gram684_run16 0 0 1 10 (129615691845372) false = box17503_0_gram684_left := by decide +kernel

private def box17503_0_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram684_run16 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram684_right : Option (Grid 11) := box17503_0_gram684_rightRows.map Grid.ofRows
private theorem box17503_0_gram684_right_eq : splitChild? row17503Orientation.signs box17503_0_gram684_run16 0 0 1 10 (129615691845372) true = box17503_0_gram684_right := by decide +kernel

private def box17503_0_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram684_left.bind (run row17503Orientation.signs 8 0x96719761612097a860a86198a69721877296978387a1a981a081a9419231))).map Grid.toRows)
private def box17503_0_gram685_run0 : Option (Grid 11) := box17503_0_gram685_run0Rows.map Grid.ofRows
private theorem box17503_0_gram685_run0_eq : (box17503_0_gram684_left.bind (run row17503Orientation.signs 8 0x96719761612097a860a86198a69721877296978387a1a981a081a9419231)) = box17503_0_gram685_run0 := by decide +kernel

private def box17503_0_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram685_run0.bind (run row17503Orientation.signs 7 0x96719761612097a860a86198a697))).map Grid.toRows)
private def box17503_0_gram685_run8 : Option (Grid 11) := box17503_0_gram685_run8Rows.map Grid.ofRows
private theorem box17503_0_gram685_run8_eq : (box17503_0_gram685_run0.bind (run row17503Orientation.signs 7 0x96719761612097a860a86198a697)) = box17503_0_gram685_run8 := by decide +kernel

private theorem box17503_0_gram685_run : box17503_0_gram684_left.bind (run row17503Orientation.signs 15 0x96719761612097a860a86198a69721877296978387a1a981a081a9419231) = box17503_0_gram685_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x96719761612097a860a86198a69721877296978387a1a981a081a9419231 box17503_0_gram685_run0_eq (box17503_0_gram685_run8_eq)

def box17503_0_gram685 : Tree 11 := .close 15 0x96719761612097a860a86198a69721877296978387a1a981a081a9419231
private theorem box17503_0_gram685_checked : box17503_0_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram684_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram685_run (by decide +kernel)

private def box17503_0_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram684_right.bind (run row17503Orientation.signs 8 0x90766072976297819231703172302130321071a890a870a8218772969783718387a1a9419231))).map Grid.toRows)
private def box17503_0_gram686_run0 : Option (Grid 11) := box17503_0_gram686_run0Rows.map Grid.ofRows
private theorem box17503_0_gram686_run0_eq : (box17503_0_gram684_right.bind (run row17503Orientation.signs 8 0x90766072976297819231703172302130321071a890a870a8218772969783718387a1a9419231)) = box17503_0_gram686_run0 := by decide +kernel

private def box17503_0_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram686_run0.bind (run row17503Orientation.signs 8 0x90766072976297819231703172302130321071a890a8))).map Grid.toRows)
private def box17503_0_gram686_run8 : Option (Grid 11) := box17503_0_gram686_run8Rows.map Grid.ofRows
private theorem box17503_0_gram686_run8_eq : (box17503_0_gram686_run0.bind (run row17503Orientation.signs 8 0x90766072976297819231703172302130321071a890a8)) = box17503_0_gram686_run8 := by decide +kernel

private def box17503_0_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram686_run8.bind (run row17503Orientation.signs 3 0x907660729762))).map Grid.toRows)
private def box17503_0_gram686_run16 : Option (Grid 11) := box17503_0_gram686_run16Rows.map Grid.ofRows
private theorem box17503_0_gram686_run16_eq : (box17503_0_gram686_run8.bind (run row17503Orientation.signs 3 0x907660729762)) = box17503_0_gram686_run16 := by decide +kernel

private theorem box17503_0_gram686_run : box17503_0_gram684_right.bind (run row17503Orientation.signs 19 0x90766072976297819231703172302130321071a890a870a8218772969783718387a1a9419231) = box17503_0_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90766072976297819231703172302130321071a890a870a8218772969783718387a1a9419231 box17503_0_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90766072976297819231703172302130321071a890a8 box17503_0_gram686_run8_eq (box17503_0_gram686_run16_eq))

def box17503_0_gram686 : Tree 11 := .close 19 0x90766072976297819231703172302130321071a890a870a8218772969783718387a1a9419231
private theorem box17503_0_gram686_checked : box17503_0_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram684_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram686_run (by decide +kernel)

def box17503_0_gram684 : Tree 11 := .split 20 0x87a39381a341439891849183938184a091844031439884a090314031439884a193814381a0818031 1 10 (129615691845372) box17503_0_gram685 box17503_0_gram686
private theorem box17503_0_gram684_checked : box17503_0_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram683_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram684_run box17503_0_gram684_left_eq box17503_0_gram684_right_eq box17503_0_gram685_checked box17503_0_gram686_checked

private def box17503_0_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram683_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a19381904151a891849183a08384a1a38143818031))).map Grid.toRows)
private def box17503_0_gram687_run0 : Option (Grid 11) := box17503_0_gram687_run0Rows.map Grid.ofRows
private theorem box17503_0_gram687_run0_eq : (box17503_0_gram683_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a19381904151a891849183a08384a1a38143818031)) = box17503_0_gram687_run0 := by decide +kernel

private def box17503_0_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a193819041))).map Grid.toRows)
private def box17503_0_gram687_run8 : Option (Grid 11) := box17503_0_gram687_run8Rows.map Grid.ofRows
private theorem box17503_0_gram687_run8_eq : (box17503_0_gram687_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a193819041)) = box17503_0_gram687_run8 := by decide +kernel

private def box17503_0_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_0_gram687_run16 : Option (Grid 11) := box17503_0_gram687_run16Rows.map Grid.ofRows
private theorem box17503_0_gram687_run16_eq : (box17503_0_gram687_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941)) = box17503_0_gram687_run16 := by decide +kernel

private def box17503_0_gram687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_0_gram687_run24 : Option (Grid 11) := box17503_0_gram687_run24Rows.map Grid.ofRows
private theorem box17503_0_gram687_run24_eq : (box17503_0_gram687_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183)) = box17503_0_gram687_run24 := by decide +kernel

private def box17503_0_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_0_gram687_run32 : Option (Grid 11) := box17503_0_gram687_run32Rows.map Grid.ofRows
private theorem box17503_0_gram687_run32_eq : (box17503_0_gram687_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183)) = box17503_0_gram687_run32 := by decide +kernel

private def box17503_0_gram687_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_run32.bind (run row17503Orientation.signs 6 0x91a89183a94193a891a89183))).map Grid.toRows)
private def box17503_0_gram687_run40 : Option (Grid 11) := box17503_0_gram687_run40Rows.map Grid.ofRows
private theorem box17503_0_gram687_run40_eq : (box17503_0_gram687_run32.bind (run row17503Orientation.signs 6 0x91a89183a94193a891a89183)) = box17503_0_gram687_run40 := by decide +kernel

private theorem box17503_0_gram687_run : box17503_0_gram683_right.bind (run row17503Orientation.signs 46 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a19381904151a891849183a08384a1a38143818031) = box17503_0_gram687_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a19381904151a891849183a08384a1a38143818031 box17503_0_gram687_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a193819041 box17503_0_gram687_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941 box17503_0_gram687_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183 box17503_0_gram687_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183 box17503_0_gram687_run32_eq (box17503_0_gram687_run40_eq)))))

private def box17503_0_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram687_run40 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram687_left : Option (Grid 11) := box17503_0_gram687_leftRows.map Grid.ofRows
private theorem box17503_0_gram687_left_eq : splitChild? row17503Orientation.signs box17503_0_gram687_run40 0 0 1 10 (129615691845372) false = box17503_0_gram687_left := by decide +kernel

private def box17503_0_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram687_run40 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram687_right : Option (Grid 11) := box17503_0_gram687_rightRows.map Grid.ofRows
private theorem box17503_0_gram687_right_eq : splitChild? row17503Orientation.signs box17503_0_gram687_run40 0 0 1 10 (129615691845372) true = box17503_0_gram687_right := by decide +kernel

private def box17503_0_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_left.bind (run row17503Orientation.signs 8 0x84909076607297a1a9417031403191a890a870a84398729687a571a497a175a184a174a192a1a081a251a941))).map Grid.toRows)
private def box17503_0_gram688_run0 : Option (Grid 11) := box17503_0_gram688_run0Rows.map Grid.ofRows
private theorem box17503_0_gram688_run0_eq : (box17503_0_gram687_left.bind (run row17503Orientation.signs 8 0x84909076607297a1a9417031403191a890a870a84398729687a571a497a175a184a174a192a1a081a251a941)) = box17503_0_gram688_run0 := by decide +kernel

private def box17503_0_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram688_run0.bind (run row17503Orientation.signs 8 0x84909076607297a1a9417031403191a890a870a84398729687a571a4))).map Grid.toRows)
private def box17503_0_gram688_run8 : Option (Grid 11) := box17503_0_gram688_run8Rows.map Grid.ofRows
private theorem box17503_0_gram688_run8_eq : (box17503_0_gram688_run0.bind (run row17503Orientation.signs 8 0x84909076607297a1a9417031403191a890a870a84398729687a571a4)) = box17503_0_gram688_run8 := by decide +kernel

private def box17503_0_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram688_run8.bind (run row17503Orientation.signs 6 0x84909076607297a1a9417031))).map Grid.toRows)
private def box17503_0_gram688_run16 : Option (Grid 11) := box17503_0_gram688_run16Rows.map Grid.ofRows
private theorem box17503_0_gram688_run16_eq : (box17503_0_gram688_run8.bind (run row17503Orientation.signs 6 0x84909076607297a1a9417031)) = box17503_0_gram688_run16 := by decide +kernel

private theorem box17503_0_gram688_run : box17503_0_gram687_left.bind (run row17503Orientation.signs 22 0x84909076607297a1a9417031403191a890a870a84398729687a571a497a175a184a174a192a1a081a251a941) = box17503_0_gram688_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x84909076607297a1a9417031403191a890a870a84398729687a571a497a175a184a174a192a1a081a251a941 box17503_0_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x84909076607297a1a9417031403191a890a870a84398729687a571a4 box17503_0_gram688_run8_eq (box17503_0_gram688_run16_eq))

def box17503_0_gram688 : Tree 11 := .close 22 0x84909076607297a1a9417031403191a890a870a84398729687a571a497a175a184a174a192a1a081a251a941
private theorem box17503_0_gram688_checked : box17503_0_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram687_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram688_run (by decide +kernel)

private def box17503_0_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram687_right.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1a251a94193a891a851a851a4a371a941))).map Grid.toRows)
private def box17503_0_gram689_run0 : Option (Grid 11) := box17503_0_gram689_run0Rows.map Grid.ofRows
private theorem box17503_0_gram689_run0_eq : (box17503_0_gram687_right.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1a251a94193a891a851a851a4a371a941)) = box17503_0_gram689_run0 := by decide +kernel

private def box17503_0_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram689_run0.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1))).map Grid.toRows)
private def box17503_0_gram689_run8 : Option (Grid 11) := box17503_0_gram689_run8Rows.map Grid.ofRows
private theorem box17503_0_gram689_run8_eq : (box17503_0_gram689_run0.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1)) = box17503_0_gram689_run8 := by decide +kernel

private def box17503_0_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram689_run8.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a8))).map Grid.toRows)
private def box17503_0_gram689_run16 : Option (Grid 11) := box17503_0_gram689_run16Rows.map Grid.ofRows
private theorem box17503_0_gram689_run16_eq : (box17503_0_gram689_run8.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a8)) = box17503_0_gram689_run16 := by decide +kernel

private def box17503_0_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram689_run16.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a82197))).map Grid.toRows)
private def box17503_0_gram689_run24 : Option (Grid 11) := box17503_0_gram689_run24Rows.map Grid.ofRows
private theorem box17503_0_gram689_run24_eq : (box17503_0_gram689_run16.bind (run row17503Orientation.signs 8 0x9062603292a1329193212130321093a891a82197)) = box17503_0_gram689_run24 := by decide +kernel

private def box17503_0_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram689_run24.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_0_gram689_run32 : Option (Grid 11) := box17503_0_gram689_run32Rows.map Grid.ofRows
private theorem box17503_0_gram689_run32_eq : (box17503_0_gram689_run24.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_0_gram689_run32 := by decide +kernel

private theorem box17503_0_gram689_run : box17503_0_gram687_right.bind (run row17503Orientation.signs 34 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1a251a94193a891a851a851a4a371a941) = box17503_0_gram689_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1a251a94193a891a851a851a4a371a941 box17503_0_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1 box17503_0_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a8 box17503_0_gram689_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9062603292a1329193212130321093a891a82197 box17503_0_gram689_run24_eq (box17503_0_gram689_run32_eq))))

def box17503_0_gram689 : Tree 11 := .close 34 0x9062603292a1329193212130321093a891a821977296927697a1a37192717251a94191a890a8729671a4918397a175a174a192a1a251a94193a891a851a851a4a371a941
private theorem box17503_0_gram689_checked : box17503_0_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram687_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram689_run (by decide +kernel)

def box17503_0_gram687 : Tree 11 := .split 46 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a87451a941918354a19381904151a891849183a08384a1a38143818031 1 10 (129615691845372) box17503_0_gram688 box17503_0_gram689
private theorem box17503_0_gram687_checked : box17503_0_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram683_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram687_run box17503_0_gram687_left_eq box17503_0_gram687_right_eq box17503_0_gram688_checked box17503_0_gram689_checked

def box17503_0_gram683 : Tree 11 := .split 7 0x84a184a554a151a8a285a083a381 1 8 (169508286910362) box17503_0_gram684 box17503_0_gram687
private theorem box17503_0_gram683_checked : box17503_0_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram671_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram683_run box17503_0_gram683_left_eq box17503_0_gram683_right_eq box17503_0_gram684_checked box17503_0_gram687_checked

def box17503_0_gram671 : Tree 11 := .split 4 0x91a451a4a371a041 8 10 (-12558258973618) box17503_0_gram672 box17503_0_gram683
private theorem box17503_0_gram671_checked : box17503_0_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram661_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram671_run box17503_0_gram671_left_eq box17503_0_gram671_right_eq box17503_0_gram672_checked box17503_0_gram683_checked

def box17503_0_gram661 : Tree 11 := .split 2 0x84318031 1 10 (116609310415177) box17503_0_gram662 box17503_0_gram671
private theorem box17503_0_gram661_checked : box17503_0_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram653_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram661_run box17503_0_gram661_left_eq box17503_0_gram661_right_eq box17503_0_gram662_checked box17503_0_gram671_checked

def box17503_0_gram653 : Tree 11 := .split 0 0x0 1 8 (144368974824377) box17503_0_gram654 box17503_0_gram661
theorem box17503_0_gram653_checked : box17503_0_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram581_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram653_run box17503_0_gram653_left_eq box17503_0_gram653_right_eq box17503_0_gram654_checked box17503_0_gram661_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

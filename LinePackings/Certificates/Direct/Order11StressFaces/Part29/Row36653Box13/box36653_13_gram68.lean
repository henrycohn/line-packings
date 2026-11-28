module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram68_run : box36653_13_gram67_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram67_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram67_left

private def box36653_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram67_left 0 0 0 8 (150724620255937) false).map Grid.toRows)
private def box36653_13_gram68_left : Option (Grid 11) := box36653_13_gram68_leftRows.map Grid.ofRows
private theorem box36653_13_gram68_left_eq : splitChild? row36653Orientation.signs box36653_13_gram67_left 0 0 0 8 (150724620255937) false = box36653_13_gram68_left := by decide +kernel

private def box36653_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram67_left 0 0 0 8 (150724620255937) true).map Grid.toRows)
private def box36653_13_gram68_right : Option (Grid 11) := box36653_13_gram68_rightRows.map Grid.ofRows
private theorem box36653_13_gram68_right_eq : splitChild? row36653Orientation.signs box36653_13_gram67_left 0 0 0 8 (150724620255937) true = box36653_13_gram68_right := by decide +kernel

private theorem box36653_13_gram69_run : box36653_13_gram68_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram68_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram68_left

private def box36653_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram68_left 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram69_left : Option (Grid 11) := box36653_13_gram69_leftRows.map Grid.ofRows
private theorem box36653_13_gram69_left_eq : splitChild? row36653Orientation.signs box36653_13_gram68_left 0 0 0 5 (51702171059239) false = box36653_13_gram69_left := by decide +kernel

private def box36653_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram68_left 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram69_right : Option (Grid 11) := box36653_13_gram69_rightRows.map Grid.ofRows
private theorem box36653_13_gram69_right_eq : splitChild? row36653Orientation.signs box36653_13_gram68_left 0 0 0 5 (51702171059239) true = box36653_13_gram69_right := by decide +kernel

private def box36653_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram69_left.bind (run row36653Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box36653_13_gram70_run0 : Option (Grid 11) := box36653_13_gram70_run0Rows.map Grid.ofRows
private theorem box36653_13_gram70_run0_eq : (box36653_13_gram69_left.bind (run row36653Orientation.signs 4 0x5021215050212150)) = box36653_13_gram70_run0 := by decide +kernel

private theorem box36653_13_gram70_run : box36653_13_gram69_left.bind (run row36653Orientation.signs 4 0x5021215050212150) = box36653_13_gram70_run0 :=
  box36653_13_gram70_run0_eq

private def box36653_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram70_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram70_left : Option (Grid 11) := box36653_13_gram70_leftRows.map Grid.ofRows
private theorem box36653_13_gram70_left_eq : splitChild? row36653Orientation.signs box36653_13_gram70_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram70_left := by decide +kernel

private def box36653_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram70_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram70_right : Option (Grid 11) := box36653_13_gram70_rightRows.map Grid.ofRows
private theorem box36653_13_gram70_right_eq : splitChild? row36653Orientation.signs box36653_13_gram70_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram70_right := by decide +kernel

private def box36653_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram70_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a254425140514210321054a8a2854081318081508210))).map Grid.toRows)
private def box36653_13_gram71_run0 : Option (Grid 11) := box36653_13_gram71_run0Rows.map Grid.ofRows
private theorem box36653_13_gram71_run0_eq : (box36653_13_gram70_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a254425140514210321054a8a2854081318081508210)) = box36653_13_gram71_run0 := by decide +kernel

private def box36653_13_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram71_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a25442514051))).map Grid.toRows)
private def box36653_13_gram71_run8 : Option (Grid 11) := box36653_13_gram71_run8Rows.map Grid.ofRows
private theorem box36653_13_gram71_run8_eq : (box36653_13_gram71_run0.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a34243804210a25442514051)) = box36653_13_gram71_run8 := by decide +kernel

private def box36653_13_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram71_run8.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_13_gram71_run16 : Option (Grid 11) := box36653_13_gram71_run16Rows.map Grid.ofRows
private theorem box36653_13_gram71_run16_eq : (box36653_13_gram71_run8.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_13_gram71_run16 := by decide +kernel

private theorem box36653_13_gram71_run : box36653_13_gram70_left.bind (run row36653Orientation.signs 19 0xa450541040a5a083a052a34243804210a254425140514210321054a8a2854081318081508210) = box36653_13_gram71_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa450541040a5a083a052a34243804210a254425140514210321054a8a2854081318081508210 box36653_13_gram71_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a052a34243804210a25442514051 box36653_13_gram71_run8_eq (box36653_13_gram71_run16_eq))

def box36653_13_gram71 : Tree 11 := .close 19 0xa450541040a5a083a052a34243804210a254425140514210321054a8a2854081318081508210
private theorem box36653_13_gram71_checked : box36653_13_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram71_run (by decide +kernel)

private def box36653_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram70_right.bind (run row36653Orientation.signs 4 0x53103180815053a8))).map Grid.toRows)
private def box36653_13_gram72_run0 : Option (Grid 11) := box36653_13_gram72_run0Rows.map Grid.ofRows
private theorem box36653_13_gram72_run0_eq : (box36653_13_gram70_right.bind (run row36653Orientation.signs 4 0x53103180815053a8)) = box36653_13_gram72_run0 := by decide +kernel

private theorem box36653_13_gram72_run : box36653_13_gram70_right.bind (run row36653Orientation.signs 4 0x53103180815053a8) = box36653_13_gram72_run0 :=
  box36653_13_gram72_run0_eq

private def box36653_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram72_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram72_left : Option (Grid 11) := box36653_13_gram72_leftRows.map Grid.ofRows
private theorem box36653_13_gram72_left_eq : splitChild? row36653Orientation.signs box36653_13_gram72_run0 0 0 0 8 (125969007956762) false = box36653_13_gram72_left := by decide +kernel

private def box36653_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram72_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram72_right : Option (Grid 11) := box36653_13_gram72_rightRows.map Grid.ofRows
private theorem box36653_13_gram72_right_eq : splitChild? row36653Orientation.signs box36653_13_gram72_run0 0 0 0 8 (125969007956762) true = box36653_13_gram72_right := by decide +kernel

private def box36653_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram72_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_13_gram73_run0 : Option (Grid 11) := box36653_13_gram73_run0Rows.map Grid.ofRows
private theorem box36653_13_gram73_run0_eq : (box36653_13_gram72_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_13_gram73_run0 := by decide +kernel

private theorem box36653_13_gram73_run : box36653_13_gram72_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_13_gram73_run0 :=
  box36653_13_gram73_run0_eq

def box36653_13_gram73 : Tree 11 := .close 2 0x80535380
private theorem box36653_13_gram73_checked : box36653_13_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram73_run (by decide +kernel)

private def box36653_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram72_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_13_gram74_run0 : Option (Grid 11) := box36653_13_gram74_run0Rows.map Grid.ofRows
private theorem box36653_13_gram74_run0_eq : (box36653_13_gram72_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_13_gram74_run0 := by decide +kernel

private theorem box36653_13_gram74_run : box36653_13_gram72_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_13_gram74_run0 :=
  box36653_13_gram74_run0_eq

def box36653_13_gram74 : Tree 11 := .close 2 0x80535380
private theorem box36653_13_gram74_checked : box36653_13_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram74_run (by decide +kernel)

def box36653_13_gram72 : Tree 11 := .split 4 0x53103180815053a8 0 8 (125969007956762) box36653_13_gram73 box36653_13_gram74
private theorem box36653_13_gram72_checked : box36653_13_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram72_run box36653_13_gram72_left_eq box36653_13_gram72_right_eq box36653_13_gram73_checked box36653_13_gram74_checked

def box36653_13_gram70 : Tree 11 := .split 4 0x5021215050212150 5 8 (-150724620255938) box36653_13_gram71 box36653_13_gram72
private theorem box36653_13_gram70_checked : box36653_13_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram70_run box36653_13_gram70_left_eq box36653_13_gram70_right_eq box36653_13_gram71_checked box36653_13_gram72_checked

private theorem box36653_13_gram75_run : box36653_13_gram69_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram69_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram69_right

private def box36653_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram69_right 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram75_left : Option (Grid 11) := box36653_13_gram75_leftRows.map Grid.ofRows
private theorem box36653_13_gram75_left_eq : splitChild? row36653Orientation.signs box36653_13_gram69_right 0 0 5 8 (-150724620255938) false = box36653_13_gram75_left := by decide +kernel

private def box36653_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram69_right 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram75_right : Option (Grid 11) := box36653_13_gram75_rightRows.map Grid.ofRows
private theorem box36653_13_gram75_right_eq : splitChild? row36653Orientation.signs box36653_13_gram69_right 0 0 5 8 (-150724620255938) true = box36653_13_gram75_right := by decide +kernel

private def box36653_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram75_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5))).map Grid.toRows)
private def box36653_13_gram76_run0 : Option (Grid 11) := box36653_13_gram76_run0Rows.map Grid.ofRows
private theorem box36653_13_gram76_run0_eq : (box36653_13_gram75_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5)) = box36653_13_gram76_run0 := by decide +kernel

private theorem box36653_13_gram76_run : box36653_13_gram75_left.bind (run row36653Orientation.signs 4 0xa15465a854a882a5) = box36653_13_gram76_run0 :=
  box36653_13_gram76_run0_eq

private def box36653_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram76_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram76_left : Option (Grid 11) := box36653_13_gram76_leftRows.map Grid.ofRows
private theorem box36653_13_gram76_left_eq : splitChild? row36653Orientation.signs box36653_13_gram76_run0 0 0 0 5 (76457783358413) false = box36653_13_gram76_left := by decide +kernel

private def box36653_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram76_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram76_right : Option (Grid 11) := box36653_13_gram76_rightRows.map Grid.ofRows
private theorem box36653_13_gram76_right_eq : splitChild? row36653Orientation.signs box36653_13_gram76_run0 0 0 0 5 (76457783358413) true = box36653_13_gram76_right := by decide +kernel

private def box36653_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram76_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_13_gram77_run0 : Option (Grid 11) := box36653_13_gram77_run0Rows.map Grid.ofRows
private theorem box36653_13_gram77_run0_eq : (box36653_13_gram76_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_13_gram77_run0 := by decide +kernel

private theorem box36653_13_gram77_run : box36653_13_gram76_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_13_gram77_run0 :=
  box36653_13_gram77_run0_eq

private def box36653_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram77_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram77_left : Option (Grid 11) := box36653_13_gram77_leftRows.map Grid.ofRows
private theorem box36653_13_gram77_left_eq : splitChild? row36653Orientation.signs box36653_13_gram77_run0 0 0 0 8 (125969007956762) false = box36653_13_gram77_left := by decide +kernel

private def box36653_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram77_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram77_right : Option (Grid 11) := box36653_13_gram77_rightRows.map Grid.ofRows
private theorem box36653_13_gram77_right_eq : splitChild? row36653Orientation.signs box36653_13_gram77_run0 0 0 0 8 (125969007956762) true = box36653_13_gram77_right := by decide +kernel

private def box36653_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram77_left.bind (run row36653Orientation.signs 8 0xa45050a8a054a083a052a34243804210321040a5a285a083318081508210))).map Grid.toRows)
private def box36653_13_gram78_run0 : Option (Grid 11) := box36653_13_gram78_run0Rows.map Grid.ofRows
private theorem box36653_13_gram78_run0_eq : (box36653_13_gram77_left.bind (run row36653Orientation.signs 8 0xa45050a8a054a083a052a34243804210321040a5a285a083318081508210)) = box36653_13_gram78_run0 := by decide +kernel

private def box36653_13_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram78_run0.bind (run row36653Orientation.signs 7 0xa45050a8a054a083a052a3424380))).map Grid.toRows)
private def box36653_13_gram78_run8 : Option (Grid 11) := box36653_13_gram78_run8Rows.map Grid.ofRows
private theorem box36653_13_gram78_run8_eq : (box36653_13_gram78_run0.bind (run row36653Orientation.signs 7 0xa45050a8a054a083a052a3424380)) = box36653_13_gram78_run8 := by decide +kernel

private theorem box36653_13_gram78_run : box36653_13_gram77_left.bind (run row36653Orientation.signs 15 0xa45050a8a054a083a052a34243804210321040a5a285a083318081508210) = box36653_13_gram78_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa45050a8a054a083a052a34243804210321040a5a285a083318081508210 box36653_13_gram78_run0_eq (box36653_13_gram78_run8_eq)

def box36653_13_gram78 : Tree 11 := .close 15 0xa45050a8a054a083a052a34243804210321040a5a285a083318081508210
private theorem box36653_13_gram78_checked : box36653_13_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram78_run (by decide +kernel)

private def box36653_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram77_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210))).map Grid.toRows)
private def box36653_13_gram79_run0 : Option (Grid 11) := box36653_13_gram79_run0Rows.map Grid.ofRows
private theorem box36653_13_gram79_run0_eq : (box36653_13_gram77_right.bind (run row36653Orientation.signs 8 0xa052438042103210a2854081318081508210)) = box36653_13_gram79_run0 := by decide +kernel

private def box36653_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram79_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_13_gram79_run8 : Option (Grid 11) := box36653_13_gram79_run8Rows.map Grid.ofRows
private theorem box36653_13_gram79_run8_eq : (box36653_13_gram79_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_13_gram79_run8 := by decide +kernel

private theorem box36653_13_gram79_run : box36653_13_gram77_right.bind (run row36653Orientation.signs 9 0xa052438042103210a2854081318081508210) = box36653_13_gram79_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052438042103210a2854081318081508210 box36653_13_gram79_run0_eq (box36653_13_gram79_run8_eq)

private def box36653_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram79_run8 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram79_left : Option (Grid 11) := box36653_13_gram79_leftRows.map Grid.ofRows
private theorem box36653_13_gram79_left_eq : splitChild? row36653Orientation.signs box36653_13_gram79_run8 0 0 5 8 (-175480232555113) false = box36653_13_gram79_left := by decide +kernel

private def box36653_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram79_run8 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram79_right : Option (Grid 11) := box36653_13_gram79_rightRows.map Grid.ofRows
private theorem box36653_13_gram79_right_eq : splitChild? row36653Orientation.signs box36653_13_gram79_run8 0 0 5 8 (-175480232555113) true = box36653_13_gram79_right := by decide +kernel

private def box36653_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram79_left.bind (run row36653Orientation.signs 8 0xa083a361a685a05461525481658031808150))).map Grid.toRows)
private def box36653_13_gram80_run0 : Option (Grid 11) := box36653_13_gram80_run0Rows.map Grid.ofRows
private theorem box36653_13_gram80_run0_eq : (box36653_13_gram79_left.bind (run row36653Orientation.signs 8 0xa083a361a685a05461525481658031808150)) = box36653_13_gram80_run0 := by decide +kernel

private def box36653_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram80_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram80_run8 : Option (Grid 11) := box36653_13_gram80_run8Rows.map Grid.ofRows
private theorem box36653_13_gram80_run8_eq : (box36653_13_gram80_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram80_run8 := by decide +kernel

private theorem box36653_13_gram80_run : box36653_13_gram79_left.bind (run row36653Orientation.signs 9 0xa083a361a685a05461525481658031808150) = box36653_13_gram80_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a361a685a05461525481658031808150 box36653_13_gram80_run0_eq (box36653_13_gram80_run8_eq)

def box36653_13_gram80 : Tree 11 := .close 9 0xa083a361a685a05461525481658031808150
private theorem box36653_13_gram80_checked : box36653_13_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram80_run (by decide +kernel)

private def box36653_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram79_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285))).map Grid.toRows)
private def box36653_13_gram81_run0 : Option (Grid 11) := box36653_13_gram81_run0Rows.map Grid.ofRows
private theorem box36653_13_gram81_run0_eq : (box36653_13_gram79_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285)) = box36653_13_gram81_run0 := by decide +kernel

private def box36653_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram81_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram81_run8 : Option (Grid 11) := box36653_13_gram81_run8Rows.map Grid.ofRows
private theorem box36653_13_gram81_run8_eq : (box36653_13_gram81_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram81_run8 := by decide +kernel

private theorem box36653_13_gram81_run : box36653_13_gram79_right.bind (run row36653Orientation.signs 9 0xa083a342421040a5a054a083a052a342a285) = box36653_13_gram81_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a342421040a5a054a083a052a342a285 box36653_13_gram81_run0_eq (box36653_13_gram81_run8_eq)

def box36653_13_gram81 : Tree 11 := .close 9 0xa083a342421040a5a054a083a052a342a285
private theorem box36653_13_gram81_checked : box36653_13_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram81_run (by decide +kernel)

def box36653_13_gram79 : Tree 11 := .split 9 0xa052438042103210a2854081318081508210 5 8 (-175480232555113) box36653_13_gram80 box36653_13_gram81
private theorem box36653_13_gram79_checked : box36653_13_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram79_run box36653_13_gram79_left_eq box36653_13_gram79_right_eq box36653_13_gram80_checked box36653_13_gram81_checked

def box36653_13_gram77 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (125969007956762) box36653_13_gram78 box36653_13_gram79
private theorem box36653_13_gram77_checked : box36653_13_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram77_run box36653_13_gram77_left_eq box36653_13_gram77_right_eq box36653_13_gram78_checked box36653_13_gram79_checked

private def box36653_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram76_right.bind (run row36653Orientation.signs 6 0x326053106052318081502150))).map Grid.toRows)
private def box36653_13_gram82_run0 : Option (Grid 11) := box36653_13_gram82_run0Rows.map Grid.ofRows
private theorem box36653_13_gram82_run0_eq : (box36653_13_gram76_right.bind (run row36653Orientation.signs 6 0x326053106052318081502150)) = box36653_13_gram82_run0 := by decide +kernel

private theorem box36653_13_gram82_run : box36653_13_gram76_right.bind (run row36653Orientation.signs 6 0x326053106052318081502150) = box36653_13_gram82_run0 :=
  box36653_13_gram82_run0_eq

private def box36653_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram82_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram82_left : Option (Grid 11) := box36653_13_gram82_leftRows.map Grid.ofRows
private theorem box36653_13_gram82_left_eq : splitChild? row36653Orientation.signs box36653_13_gram82_run0 0 0 0 8 (125969007956762) false = box36653_13_gram82_left := by decide +kernel

private def box36653_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram82_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram82_right : Option (Grid 11) := box36653_13_gram82_rightRows.map Grid.ofRows
private theorem box36653_13_gram82_right_eq : splitChild? row36653Orientation.signs box36653_13_gram82_run0 0 0 0 8 (125969007956762) true = box36653_13_gram82_right := by decide +kernel

private def box36653_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram82_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_13_gram83_run0 : Option (Grid 11) := box36653_13_gram83_run0Rows.map Grid.ofRows
private theorem box36653_13_gram83_run0_eq : (box36653_13_gram82_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_13_gram83_run0 := by decide +kernel

private theorem box36653_13_gram83_run : box36653_13_gram82_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_13_gram83_run0 :=
  box36653_13_gram83_run0_eq

private def box36653_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram83_run0 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram83_left : Option (Grid 11) := box36653_13_gram83_leftRows.map Grid.ofRows
private theorem box36653_13_gram83_left_eq : splitChild? row36653Orientation.signs box36653_13_gram83_run0 0 0 5 8 (-175480232555113) false = box36653_13_gram83_left := by decide +kernel

private def box36653_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram83_run0 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram83_right : Option (Grid 11) := box36653_13_gram83_rightRows.map Grid.ofRows
private theorem box36653_13_gram83_right_eq : splitChild? row36653Orientation.signs box36653_13_gram83_run0 0 0 5 8 (-175480232555113) true = box36653_13_gram83_right := by decide +kernel

private def box36653_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram83_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8))).map Grid.toRows)
private def box36653_13_gram84_run0 : Option (Grid 11) := box36653_13_gram84_run0Rows.map Grid.ofRows
private theorem box36653_13_gram84_run0_eq : (box36653_13_gram83_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8)) = box36653_13_gram84_run0 := by decide +kernel

private theorem box36653_13_gram84_run : box36653_13_gram83_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8) = box36653_13_gram84_run0 :=
  box36653_13_gram84_run0_eq

def box36653_13_gram84 : Tree 11 := .close 7 0xa083a360a685a054605265a854a8
private theorem box36653_13_gram84_checked : box36653_13_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram84_run (by decide +kernel)

private def box36653_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram83_right.bind (run row36653Orientation.signs 8 0xa083a360a083a321a120a685a0836052a321a12065a8a285a085))).map Grid.toRows)
private def box36653_13_gram85_run0 : Option (Grid 11) := box36653_13_gram85_run0Rows.map Grid.ofRows
private theorem box36653_13_gram85_run0_eq : (box36653_13_gram83_right.bind (run row36653Orientation.signs 8 0xa083a360a083a321a120a685a0836052a321a12065a8a285a085)) = box36653_13_gram85_run0 := by decide +kernel

private def box36653_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram85_run0.bind (run row36653Orientation.signs 5 0xa083a360a083a321a120))).map Grid.toRows)
private def box36653_13_gram85_run8 : Option (Grid 11) := box36653_13_gram85_run8Rows.map Grid.ofRows
private theorem box36653_13_gram85_run8_eq : (box36653_13_gram85_run0.bind (run row36653Orientation.signs 5 0xa083a360a083a321a120)) = box36653_13_gram85_run8 := by decide +kernel

private theorem box36653_13_gram85_run : box36653_13_gram83_right.bind (run row36653Orientation.signs 13 0xa083a360a083a321a120a685a0836052a321a12065a8a285a085) = box36653_13_gram85_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a360a083a321a120a685a0836052a321a12065a8a285a085 box36653_13_gram85_run0_eq (box36653_13_gram85_run8_eq)

def box36653_13_gram85 : Tree 11 := .close 13 0xa083a360a083a321a120a685a0836052a321a12065a8a285a085
private theorem box36653_13_gram85_checked : box36653_13_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram85_run (by decide +kernel)

def box36653_13_gram83 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-175480232555113) box36653_13_gram84 box36653_13_gram85
private theorem box36653_13_gram83_checked : box36653_13_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram83_run box36653_13_gram83_left_eq box36653_13_gram83_right_eq box36653_13_gram84_checked box36653_13_gram85_checked

private def box36653_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram82_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210))).map Grid.toRows)
private def box36653_13_gram86_run0 : Option (Grid 11) := box36653_13_gram86_run0Rows.map Grid.ofRows
private theorem box36653_13_gram86_run0_eq : (box36653_13_gram82_right.bind (run row36653Orientation.signs 8 0xa05243804210a2854085a083605265808210)) = box36653_13_gram86_run0 := by decide +kernel

private def box36653_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram86_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_13_gram86_run8 : Option (Grid 11) := box36653_13_gram86_run8Rows.map Grid.ofRows
private theorem box36653_13_gram86_run8_eq : (box36653_13_gram86_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_13_gram86_run8 := by decide +kernel

private theorem box36653_13_gram86_run : box36653_13_gram82_right.bind (run row36653Orientation.signs 9 0xa05243804210a2854085a083605265808210) = box36653_13_gram86_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05243804210a2854085a083605265808210 box36653_13_gram86_run0_eq (box36653_13_gram86_run8_eq)

private def box36653_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram86_run8 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram86_left : Option (Grid 11) := box36653_13_gram86_leftRows.map Grid.ofRows
private theorem box36653_13_gram86_left_eq : splitChild? row36653Orientation.signs box36653_13_gram86_run8 0 0 5 8 (-175480232555113) false = box36653_13_gram86_left := by decide +kernel

private def box36653_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram86_run8 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram86_right : Option (Grid 11) := box36653_13_gram86_rightRows.map Grid.ofRows
private theorem box36653_13_gram86_right_eq : splitChild? row36653Orientation.signs box36653_13_gram86_run8 0 0 5 8 (-175480232555113) true = box36653_13_gram86_right := by decide +kernel

private def box36653_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram86_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a685408560526580))).map Grid.toRows)
private def box36653_13_gram87_run0 : Option (Grid 11) := box36653_13_gram87_run0Rows.map Grid.ofRows
private theorem box36653_13_gram87_run0_eq : (box36653_13_gram86_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a685408560526580)) = box36653_13_gram87_run0 := by decide +kernel

private theorem box36653_13_gram87_run : box36653_13_gram86_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a685408560526580) = box36653_13_gram87_run0 :=
  box36653_13_gram87_run0_eq

def box36653_13_gram87 : Tree 11 := .close 8 0xa054a083a36054a8a685408560526580
private theorem box36653_13_gram87_checked : box36653_13_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram87_run (by decide +kernel)

private def box36653_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram86_right.bind (run row36653Orientation.signs 8 0x325053a832a850a4a054a083a380a36053606530541053a840a5a083a3424286a05464a2a052a685a285))).map Grid.toRows)
private def box36653_13_gram88_run0 : Option (Grid 11) := box36653_13_gram88_run0Rows.map Grid.ofRows
private theorem box36653_13_gram88_run0_eq : (box36653_13_gram86_right.bind (run row36653Orientation.signs 8 0x325053a832a850a4a054a083a380a36053606530541053a840a5a083a3424286a05464a2a052a685a285)) = box36653_13_gram88_run0 := by decide +kernel

private def box36653_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram88_run0.bind (run row36653Orientation.signs 8 0x325053a832a850a4a054a083a380a36053606530541053a840a5))).map Grid.toRows)
private def box36653_13_gram88_run8 : Option (Grid 11) := box36653_13_gram88_run8Rows.map Grid.ofRows
private theorem box36653_13_gram88_run8_eq : (box36653_13_gram88_run0.bind (run row36653Orientation.signs 8 0x325053a832a850a4a054a083a380a36053606530541053a840a5)) = box36653_13_gram88_run8 := by decide +kernel

private def box36653_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram88_run8.bind (run row36653Orientation.signs 5 0x325053a832a850a4a054))).map Grid.toRows)
private def box36653_13_gram88_run16 : Option (Grid 11) := box36653_13_gram88_run16Rows.map Grid.ofRows
private theorem box36653_13_gram88_run16_eq : (box36653_13_gram88_run8.bind (run row36653Orientation.signs 5 0x325053a832a850a4a054)) = box36653_13_gram88_run16 := by decide +kernel

private theorem box36653_13_gram88_run : box36653_13_gram86_right.bind (run row36653Orientation.signs 21 0x325053a832a850a4a054a083a380a36053606530541053a840a5a083a3424286a05464a2a052a685a285) = box36653_13_gram88_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x325053a832a850a4a054a083a380a36053606530541053a840a5a083a3424286a05464a2a052a685a285 box36653_13_gram88_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x325053a832a850a4a054a083a380a36053606530541053a840a5 box36653_13_gram88_run8_eq (box36653_13_gram88_run16_eq))

def box36653_13_gram88 : Tree 11 := .close 21 0x325053a832a850a4a054a083a380a36053606530541053a840a5a083a3424286a05464a2a052a685a285
private theorem box36653_13_gram88_checked : box36653_13_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram88_run (by decide +kernel)

def box36653_13_gram86 : Tree 11 := .split 9 0xa05243804210a2854085a083605265808210 5 8 (-175480232555113) box36653_13_gram87 box36653_13_gram88
private theorem box36653_13_gram86_checked : box36653_13_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram86_run box36653_13_gram86_left_eq box36653_13_gram86_right_eq box36653_13_gram87_checked box36653_13_gram88_checked

def box36653_13_gram82 : Tree 11 := .split 6 0x326053106052318081502150 0 8 (125969007956762) box36653_13_gram83 box36653_13_gram86
private theorem box36653_13_gram82_checked : box36653_13_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram82_run box36653_13_gram82_left_eq box36653_13_gram82_right_eq box36653_13_gram83_checked box36653_13_gram86_checked

def box36653_13_gram76 : Tree 11 := .split 4 0xa15465a854a882a5 0 5 (76457783358413) box36653_13_gram77 box36653_13_gram82
private theorem box36653_13_gram76_checked : box36653_13_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram76_run box36653_13_gram76_left_eq box36653_13_gram76_right_eq box36653_13_gram77_checked box36653_13_gram82_checked

private def box36653_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram75_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram89_run0 : Option (Grid 11) := box36653_13_gram89_run0Rows.map Grid.ofRows
private theorem box36653_13_gram89_run0_eq : (box36653_13_gram75_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram89_run0 := by decide +kernel

private theorem box36653_13_gram89_run : box36653_13_gram75_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram89_run0 :=
  box36653_13_gram89_run0_eq

private def box36653_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram89_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram89_left : Option (Grid 11) := box36653_13_gram89_leftRows.map Grid.ofRows
private theorem box36653_13_gram89_left_eq : splitChild? row36653Orientation.signs box36653_13_gram89_run0 0 0 0 5 (76457783358413) false = box36653_13_gram89_left := by decide +kernel

private def box36653_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram89_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram89_right : Option (Grid 11) := box36653_13_gram89_rightRows.map Grid.ofRows
private theorem box36653_13_gram89_right_eq : splitChild? row36653Orientation.signs box36653_13_gram89_run0 0 0 0 5 (76457783358413) true = box36653_13_gram89_right := by decide +kernel

private theorem box36653_13_gram90_run : box36653_13_gram89_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram89_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram89_left

private def box36653_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram89_left 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram90_left : Option (Grid 11) := box36653_13_gram90_leftRows.map Grid.ofRows
private theorem box36653_13_gram90_left_eq : splitChild? row36653Orientation.signs box36653_13_gram89_left 0 0 0 8 (125969007956762) false = box36653_13_gram90_left := by decide +kernel

private def box36653_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram89_left 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram90_right : Option (Grid 11) := box36653_13_gram90_rightRows.map Grid.ofRows
private theorem box36653_13_gram90_right_eq : splitChild? row36653Orientation.signs box36653_13_gram89_left 0 0 0 8 (125969007956762) true = box36653_13_gram90_right := by decide +kernel

private def box36653_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram90_left.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a05253808530a285508353805310318082508150))).map Grid.toRows)
private def box36653_13_gram91_run0 : Option (Grid 11) := box36653_13_gram91_run0Rows.map Grid.ofRows
private theorem box36653_13_gram91_run0_eq : (box36653_13_gram90_left.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a05253808530a285508353805310318082508150)) = box36653_13_gram91_run0 := by decide +kernel

private def box36653_13_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram91_run0.bind (run row36653Orientation.signs 7 0x80a5a085a08350838053a0525380))).map Grid.toRows)
private def box36653_13_gram91_run8 : Option (Grid 11) := box36653_13_gram91_run8Rows.map Grid.ofRows
private theorem box36653_13_gram91_run8_eq : (box36653_13_gram91_run0.bind (run row36653Orientation.signs 7 0x80a5a085a08350838053a0525380)) = box36653_13_gram91_run8 := by decide +kernel

private theorem box36653_13_gram91_run : box36653_13_gram90_left.bind (run row36653Orientation.signs 15 0x80a5a085a08350838053a05253808530a285508353805310318082508150) = box36653_13_gram91_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a085a08350838053a05253808530a285508353805310318082508150 box36653_13_gram91_run0_eq (box36653_13_gram91_run8_eq)

def box36653_13_gram91 : Tree 11 := .close 15 0x80a5a085a08350838053a05253808530a285508353805310318082508150
private theorem box36653_13_gram91_checked : box36653_13_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram91_run (by decide +kernel)

private def box36653_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram90_right.bind (run row36653Orientation.signs 8 0xa052a285825050835380531031808150))).map Grid.toRows)
private def box36653_13_gram92_run0 : Option (Grid 11) := box36653_13_gram92_run0Rows.map Grid.ofRows
private theorem box36653_13_gram92_run0_eq : (box36653_13_gram90_right.bind (run row36653Orientation.signs 8 0xa052a285825050835380531031808150)) = box36653_13_gram92_run0 := by decide +kernel

private theorem box36653_13_gram92_run : box36653_13_gram90_right.bind (run row36653Orientation.signs 8 0xa052a285825050835380531031808150) = box36653_13_gram92_run0 :=
  box36653_13_gram92_run0_eq

private def box36653_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram92_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram92_left : Option (Grid 11) := box36653_13_gram92_leftRows.map Grid.ofRows
private theorem box36653_13_gram92_left_eq : splitChild? row36653Orientation.signs box36653_13_gram92_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram92_left := by decide +kernel

private def box36653_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram92_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram92_right : Option (Grid 11) := box36653_13_gram92_rightRows.map Grid.ofRows
private theorem box36653_13_gram92_right_eq : splitChild? row36653Orientation.signs box36653_13_gram92_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram92_right := by decide +kernel

private def box36653_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram92_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a0835083a052538053a8a285))).map Grid.toRows)
private def box36653_13_gram93_run0 : Option (Grid 11) := box36653_13_gram93_run0Rows.map Grid.ofRows
private theorem box36653_13_gram93_run0_eq : (box36653_13_gram92_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a0835083a052538053a8a285)) = box36653_13_gram93_run0 := by decide +kernel

private def box36653_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram93_run0.bind (run row36653Orientation.signs 1 0x30a5))).map Grid.toRows)
private def box36653_13_gram93_run8 : Option (Grid 11) := box36653_13_gram93_run8Rows.map Grid.ofRows
private theorem box36653_13_gram93_run8_eq : (box36653_13_gram93_run0.bind (run row36653Orientation.signs 1 0x30a5)) = box36653_13_gram93_run8 := by decide +kernel

private theorem box36653_13_gram93_run : box36653_13_gram92_left.bind (run row36653Orientation.signs 9 0x30a5a385a085a0835083a052538053a8a285) = box36653_13_gram93_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x30a5a385a085a0835083a052538053a8a285 box36653_13_gram93_run0_eq (box36653_13_gram93_run8_eq)

def box36653_13_gram93 : Tree 11 := .close 9 0x30a5a385a085a0835083a052538053a8a285
private theorem box36653_13_gram93_checked : box36653_13_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram93_run (by decide +kernel)

private def box36653_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram92_right.bind (run row36653Orientation.signs 7 0x30a5a385a085a083508380535380))).map Grid.toRows)
private def box36653_13_gram94_run0 : Option (Grid 11) := box36653_13_gram94_run0Rows.map Grid.ofRows
private theorem box36653_13_gram94_run0_eq : (box36653_13_gram92_right.bind (run row36653Orientation.signs 7 0x30a5a385a085a083508380535380)) = box36653_13_gram94_run0 := by decide +kernel

private theorem box36653_13_gram94_run : box36653_13_gram92_right.bind (run row36653Orientation.signs 7 0x30a5a385a085a083508380535380) = box36653_13_gram94_run0 :=
  box36653_13_gram94_run0_eq

def box36653_13_gram94 : Tree 11 := .close 7 0x30a5a385a085a083508380535380
private theorem box36653_13_gram94_checked : box36653_13_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram94_run (by decide +kernel)

def box36653_13_gram92 : Tree 11 := .split 8 0xa052a285825050835380531031808150 5 8 (-125969007956764) box36653_13_gram93 box36653_13_gram94
private theorem box36653_13_gram92_checked : box36653_13_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram92_run box36653_13_gram92_left_eq box36653_13_gram92_right_eq box36653_13_gram93_checked box36653_13_gram94_checked

def box36653_13_gram90 : Tree 11 := .split 0 0x0 0 8 (125969007956762) box36653_13_gram91 box36653_13_gram92
private theorem box36653_13_gram90_checked : box36653_13_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram90_run box36653_13_gram90_left_eq box36653_13_gram90_right_eq box36653_13_gram91_checked box36653_13_gram92_checked

private def box36653_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram89_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram95_run0 : Option (Grid 11) := box36653_13_gram95_run0Rows.map Grid.ofRows
private theorem box36653_13_gram95_run0_eq : (box36653_13_gram89_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram95_run0 := by decide +kernel

private theorem box36653_13_gram95_run : box36653_13_gram89_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram95_run0 :=
  box36653_13_gram95_run0_eq

private def box36653_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram95_run0 0 0 0 8 (125969007956762) false).map Grid.toRows)
private def box36653_13_gram95_left : Option (Grid 11) := box36653_13_gram95_leftRows.map Grid.ofRows
private theorem box36653_13_gram95_left_eq : splitChild? row36653Orientation.signs box36653_13_gram95_run0 0 0 0 8 (125969007956762) false = box36653_13_gram95_left := by decide +kernel

private def box36653_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram95_run0 0 0 0 8 (125969007956762) true).map Grid.toRows)
private def box36653_13_gram95_right : Option (Grid 11) := box36653_13_gram95_rightRows.map Grid.ofRows
private theorem box36653_13_gram95_right_eq : splitChild? row36653Orientation.signs box36653_13_gram95_run0 0 0 0 8 (125969007956762) true = box36653_13_gram95_right := by decide +kernel

private def box36653_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram95_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_13_gram96_run0 : Option (Grid 11) := box36653_13_gram96_run0Rows.map Grid.ofRows
private theorem box36653_13_gram96_run0_eq : (box36653_13_gram95_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_13_gram96_run0 := by decide +kernel

private theorem box36653_13_gram96_run : box36653_13_gram95_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_13_gram96_run0 :=
  box36653_13_gram96_run0_eq

private def box36653_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram96_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram96_left : Option (Grid 11) := box36653_13_gram96_leftRows.map Grid.ofRows
private theorem box36653_13_gram96_left_eq : splitChild? row36653Orientation.signs box36653_13_gram96_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram96_left := by decide +kernel

private def box36653_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram96_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram96_right : Option (Grid 11) := box36653_13_gram96_rightRows.map Grid.ofRows
private theorem box36653_13_gram96_right_eq : splitChild? row36653Orientation.signs box36653_13_gram96_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram96_right := by decide +kernel

private def box36653_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram96_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150a12050a8a285a085a0528210a2858150))).map Grid.toRows)
private def box36653_13_gram97_run0 : Option (Grid 11) := box36653_13_gram97_run0Rows.map Grid.ofRows
private theorem box36653_13_gram97_run0_eq : (box36653_13_gram96_left.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150a12050a8a285a085a0528210a2858150)) = box36653_13_gram97_run0 := by decide +kernel

private def box36653_13_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram97_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150))).map Grid.toRows)
private def box36653_13_gram97_run8 : Option (Grid 11) := box36653_13_gram97_run8Rows.map Grid.ofRows
private theorem box36653_13_gram97_run8_eq : (box36653_13_gram97_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a321a180318081502150)) = box36653_13_gram97_run8 := by decide +kernel

private def box36653_13_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram97_run8.bind (run row36653Orientation.signs 1 0x50a8))).map Grid.toRows)
private def box36653_13_gram97_run16 : Option (Grid 11) := box36653_13_gram97_run16Rows.map Grid.ofRows
private theorem box36653_13_gram97_run16_eq : (box36653_13_gram97_run8.bind (run row36653Orientation.signs 1 0x50a8)) = box36653_13_gram97_run16 := by decide +kernel

private theorem box36653_13_gram97_run : box36653_13_gram96_left.bind (run row36653Orientation.signs 17 0x50a880a5a085a083a321a180318081502150a12050a8a285a085a0528210a2858150) = box36653_13_gram97_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x50a880a5a085a083a321a180318081502150a12050a8a285a085a0528210a2858150 box36653_13_gram97_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x50a880a5a085a083a321a180318081502150 box36653_13_gram97_run8_eq (box36653_13_gram97_run16_eq))

def box36653_13_gram97 : Tree 11 := .close 17 0x50a880a5a085a083a321a180318081502150a12050a8a285a085a0528210a2858150
private theorem box36653_13_gram97_checked : box36653_13_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram97_run (by decide +kernel)

private def box36653_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram96_right.bind (run row36653Orientation.signs 6 0xa380a35050a880a5a0855380))).map Grid.toRows)
private def box36653_13_gram98_run0 : Option (Grid 11) := box36653_13_gram98_run0Rows.map Grid.ofRows
private theorem box36653_13_gram98_run0_eq : (box36653_13_gram96_right.bind (run row36653Orientation.signs 6 0xa380a35050a880a5a0855380)) = box36653_13_gram98_run0 := by decide +kernel

private theorem box36653_13_gram98_run : box36653_13_gram96_right.bind (run row36653Orientation.signs 6 0xa380a35050a880a5a0855380) = box36653_13_gram98_run0 :=
  box36653_13_gram98_run0_eq

def box36653_13_gram98 : Tree 11 := .close 6 0xa380a35050a880a5a0855380
private theorem box36653_13_gram98_checked : box36653_13_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram98_run (by decide +kernel)

def box36653_13_gram96 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-125969007956764) box36653_13_gram97 box36653_13_gram98
private theorem box36653_13_gram96_checked : box36653_13_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram96_run box36653_13_gram96_left_eq box36653_13_gram96_right_eq box36653_13_gram97_checked box36653_13_gram98_checked

private def box36653_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram95_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram99_run0 : Option (Grid 11) := box36653_13_gram99_run0Rows.map Grid.ofRows
private theorem box36653_13_gram99_run0_eq : (box36653_13_gram95_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram99_run0 := by decide +kernel

private theorem box36653_13_gram99_run : box36653_13_gram95_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram99_run0 :=
  box36653_13_gram99_run0_eq

private def box36653_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram99_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram99_left : Option (Grid 11) := box36653_13_gram99_leftRows.map Grid.ofRows
private theorem box36653_13_gram99_left_eq : splitChild? row36653Orientation.signs box36653_13_gram99_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram99_left := by decide +kernel

private def box36653_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram99_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram99_right : Option (Grid 11) := box36653_13_gram99_rightRows.map Grid.ofRows
private theorem box36653_13_gram99_right_eq : splitChild? row36653Orientation.signs box36653_13_gram99_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram99_right := by decide +kernel

private def box36653_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram99_left.bind (run row36653Orientation.signs 5 0xa2856582821031808150))).map Grid.toRows)
private def box36653_13_gram100_run0 : Option (Grid 11) := box36653_13_gram100_run0Rows.map Grid.ofRows
private theorem box36653_13_gram100_run0_eq : (box36653_13_gram99_left.bind (run row36653Orientation.signs 5 0xa2856582821031808150)) = box36653_13_gram100_run0 := by decide +kernel

private theorem box36653_13_gram100_run : box36653_13_gram99_left.bind (run row36653Orientation.signs 5 0xa2856582821031808150) = box36653_13_gram100_run0 :=
  box36653_13_gram100_run0_eq

private def box36653_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram100_run0 0 0 0 5 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram100_left : Option (Grid 11) := box36653_13_gram100_leftRows.map Grid.ofRows
private theorem box36653_13_gram100_left_eq : splitChild? row36653Orientation.signs box36653_13_gram100_run0 0 0 0 5 (88835589508000) false = box36653_13_gram100_left := by decide +kernel

private def box36653_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram100_run0 0 0 0 5 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram100_right : Option (Grid 11) := box36653_13_gram100_rightRows.map Grid.ofRows
private theorem box36653_13_gram100_right_eq : splitChild? row36653Orientation.signs box36653_13_gram100_run0 0 0 0 5 (88835589508000) true = box36653_13_gram100_right := by decide +kernel

private def box36653_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram100_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310))).map Grid.toRows)
private def box36653_13_gram101_run0 : Option (Grid 11) := box36653_13_gram101_run0Rows.map Grid.ofRows
private theorem box36653_13_gram101_run0_eq : (box36653_13_gram100_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310)) = box36653_13_gram101_run0 := by decide +kernel

private theorem box36653_13_gram101_run : box36653_13_gram100_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310) = box36653_13_gram101_run0 :=
  box36653_13_gram101_run0_eq

def box36653_13_gram101 : Tree 11 := .close 6 0xa083a350a085a05253805310
private theorem box36653_13_gram101_checked : box36653_13_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram101_run (by decide +kernel)

private def box36653_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram100_right.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a34232604286a2855380438053608210421064a8a685605240814051318081502150))).map Grid.toRows)
private def box36653_13_gram102_run0 : Option (Grid 11) := box36653_13_gram102_run0Rows.map Grid.ofRows
private theorem box36653_13_gram102_run0_eq : (box36653_13_gram100_right.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a34232604286a2855380438053608210421064a8a685605240814051318081502150)) = box36653_13_gram102_run0 := by decide +kernel

private def box36653_13_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram102_run0.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a34232604286a28553804380536082104210))).map Grid.toRows)
private def box36653_13_gram102_run8 : Option (Grid 11) := box36653_13_gram102_run8Rows.map Grid.ofRows
private theorem box36653_13_gram102_run8_eq : (box36653_13_gram102_run0.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a34232604286a28553804380536082104210)) = box36653_13_gram102_run8 := by decide +kernel

private def box36653_13_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram102_run8.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a342))).map Grid.toRows)
private def box36653_13_gram102_run16 : Option (Grid 11) := box36653_13_gram102_run16Rows.map Grid.ofRows
private theorem box36653_13_gram102_run16_eq : (box36653_13_gram102_run8.bind (run row36653Orientation.signs 8 0xa083a3213150a12053a8a085a083a052a342)) = box36653_13_gram102_run16 := by decide +kernel

private def box36653_13_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram102_run16.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram102_run24 : Option (Grid 11) := box36653_13_gram102_run24Rows.map Grid.ofRows
private theorem box36653_13_gram102_run24_eq : (box36653_13_gram102_run16.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram102_run24 := by decide +kernel

private theorem box36653_13_gram102_run : box36653_13_gram100_right.bind (run row36653Orientation.signs 25 0xa083a3213150a12053a8a085a083a052a34232604286a2855380438053608210421064a8a685605240814051318081502150) = box36653_13_gram102_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa083a3213150a12053a8a085a083a052a34232604286a2855380438053608210421064a8a685605240814051318081502150 box36653_13_gram102_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa083a3213150a12053a8a085a083a052a34232604286a28553804380536082104210 box36653_13_gram102_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa083a3213150a12053a8a085a083a052a342 box36653_13_gram102_run16_eq (box36653_13_gram102_run24_eq)))

def box36653_13_gram102 : Tree 11 := .close 25 0xa083a3213150a12053a8a085a083a052a34232604286a2855380438053608210421064a8a685605240814051318081502150
private theorem box36653_13_gram102_checked : box36653_13_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram102_run (by decide +kernel)

def box36653_13_gram100 : Tree 11 := .split 5 0xa2856582821031808150 0 5 (88835589508000) box36653_13_gram101 box36653_13_gram102
private theorem box36653_13_gram100_checked : box36653_13_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram100_run box36653_13_gram100_left_eq box36653_13_gram100_right_eq box36653_13_gram101_checked box36653_13_gram102_checked

private def box36653_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram99_right.bind (run row36653Orientation.signs 8 0x835053a8a321318081502150a2855083821053a8a18553808150))).map Grid.toRows)
private def box36653_13_gram103_run0 : Option (Grid 11) := box36653_13_gram103_run0Rows.map Grid.ofRows
private theorem box36653_13_gram103_run0_eq : (box36653_13_gram99_right.bind (run row36653Orientation.signs 8 0x835053a8a321318081502150a2855083821053a8a18553808150)) = box36653_13_gram103_run0 := by decide +kernel

private def box36653_13_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram103_run0.bind (run row36653Orientation.signs 5 0x835053a8a32131808150))).map Grid.toRows)
private def box36653_13_gram103_run8 : Option (Grid 11) := box36653_13_gram103_run8Rows.map Grid.ofRows
private theorem box36653_13_gram103_run8_eq : (box36653_13_gram103_run0.bind (run row36653Orientation.signs 5 0x835053a8a32131808150)) = box36653_13_gram103_run8 := by decide +kernel

private theorem box36653_13_gram103_run : box36653_13_gram99_right.bind (run row36653Orientation.signs 13 0x835053a8a321318081502150a2855083821053a8a18553808150) = box36653_13_gram103_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x835053a8a321318081502150a2855083821053a8a18553808150 box36653_13_gram103_run0_eq (box36653_13_gram103_run8_eq)

def box36653_13_gram103 : Tree 11 := .close 13 0x835053a8a321318081502150a2855083821053a8a18553808150
private theorem box36653_13_gram103_checked : box36653_13_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram103_run (by decide +kernel)

def box36653_13_gram99 : Tree 11 := .split 3 0x531031808150 5 8 (-125969007956764) box36653_13_gram100 box36653_13_gram103
private theorem box36653_13_gram99_checked : box36653_13_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram99_run box36653_13_gram99_left_eq box36653_13_gram99_right_eq box36653_13_gram100_checked box36653_13_gram103_checked

def box36653_13_gram95 : Tree 11 := .split 1 0x2150 0 8 (125969007956762) box36653_13_gram96 box36653_13_gram99
private theorem box36653_13_gram95_checked : box36653_13_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram95_run box36653_13_gram95_left_eq box36653_13_gram95_right_eq box36653_13_gram96_checked box36653_13_gram99_checked

def box36653_13_gram89 : Tree 11 := .split 1 0x53a8 0 5 (76457783358413) box36653_13_gram90 box36653_13_gram95
private theorem box36653_13_gram89_checked : box36653_13_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram89_run box36653_13_gram89_left_eq box36653_13_gram89_right_eq box36653_13_gram90_checked box36653_13_gram95_checked

def box36653_13_gram75 : Tree 11 := .split 0 0x0 5 8 (-150724620255938) box36653_13_gram76 box36653_13_gram89
private theorem box36653_13_gram75_checked : box36653_13_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram75_run box36653_13_gram75_left_eq box36653_13_gram75_right_eq box36653_13_gram76_checked box36653_13_gram89_checked

def box36653_13_gram69 : Tree 11 := .split 0 0x0 0 5 (51702171059239) box36653_13_gram70 box36653_13_gram75
private theorem box36653_13_gram69_checked : box36653_13_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram69_run box36653_13_gram69_left_eq box36653_13_gram69_right_eq box36653_13_gram70_checked box36653_13_gram75_checked

private def box36653_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram68_right.bind (run row36653Orientation.signs 2 0x60838130))).map Grid.toRows)
private def box36653_13_gram104_run0 : Option (Grid 11) := box36653_13_gram104_run0Rows.map Grid.ofRows
private theorem box36653_13_gram104_run0_eq : (box36653_13_gram68_right.bind (run row36653Orientation.signs 2 0x60838130)) = box36653_13_gram104_run0 := by decide +kernel

private theorem box36653_13_gram104_run : box36653_13_gram68_right.bind (run row36653Orientation.signs 2 0x60838130) = box36653_13_gram104_run0 :=
  box36653_13_gram104_run0_eq

private def box36653_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram104_run0 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram104_left : Option (Grid 11) := box36653_13_gram104_leftRows.map Grid.ofRows
private theorem box36653_13_gram104_left_eq : splitChild? row36653Orientation.signs box36653_13_gram104_run0 0 0 0 5 (51702171059239) false = box36653_13_gram104_left := by decide +kernel

private def box36653_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram104_run0 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram104_right : Option (Grid 11) := box36653_13_gram104_rightRows.map Grid.ofRows
private theorem box36653_13_gram104_right_eq : splitChild? row36653Orientation.signs box36653_13_gram104_run0 0 0 0 5 (51702171059239) true = box36653_13_gram104_right := by decide +kernel

private def box36653_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram104_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520))).map Grid.toRows)
private def box36653_13_gram105_run0 : Option (Grid 11) := box36653_13_gram105_run0Rows.map Grid.ofRows
private theorem box36653_13_gram105_run0_eq : (box36653_13_gram104_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520)) = box36653_13_gram105_run0 := by decide +kernel

private theorem box36653_13_gram105_run : box36653_13_gram104_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520) = box36653_13_gram105_run0 :=
  box36653_13_gram105_run0_eq

private def box36653_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram105_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram105_left : Option (Grid 11) := box36653_13_gram105_leftRows.map Grid.ofRows
private theorem box36653_13_gram105_left_eq : splitChild? row36653Orientation.signs box36653_13_gram105_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram105_left := by decide +kernel

private def box36653_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram105_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram105_right : Option (Grid 11) := box36653_13_gram105_rightRows.map Grid.ofRows
private theorem box36653_13_gram105_right_eq : splitChild? row36653Orientation.signs box36653_13_gram105_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram105_right := by decide +kernel

private def box36653_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram105_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3423210a2544251438053603160421054a8a2854085615221508210))).map Grid.toRows)
private def box36653_13_gram106_run0 : Option (Grid 11) := box36653_13_gram106_run0Rows.map Grid.ofRows
private theorem box36653_13_gram106_run0_eq : (box36653_13_gram105_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3423210a2544251438053603160421054a8a2854085615221508210)) = box36653_13_gram106_run0 := by decide +kernel

private def box36653_13_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram106_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3423210a254425143805360))).map Grid.toRows)
private def box36653_13_gram106_run8 : Option (Grid 11) := box36653_13_gram106_run8Rows.map Grid.ofRows
private theorem box36653_13_gram106_run8_eq : (box36653_13_gram106_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3423210a254425143805360)) = box36653_13_gram106_run8 := by decide +kernel

private def box36653_13_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram106_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_13_gram106_run16 : Option (Grid 11) := box36653_13_gram106_run16Rows.map Grid.ofRows
private theorem box36653_13_gram106_run16_eq : (box36653_13_gram106_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_13_gram106_run16 := by decide +kernel

private theorem box36653_13_gram106_run : box36653_13_gram105_left.bind (run row36653Orientation.signs 17 0x6350653053a8a3423210a2544251438053603160421054a8a2854085615221508210) = box36653_13_gram106_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a8a3423210a2544251438053603160421054a8a2854085615221508210 box36653_13_gram106_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a8a3423210a254425143805360 box36653_13_gram106_run8_eq (box36653_13_gram106_run16_eq))

def box36653_13_gram106 : Tree 11 := .close 17 0x6350653053a8a3423210a2544251438053603160421054a8a2854085615221508210
private theorem box36653_13_gram106_checked : box36653_13_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram106_run (by decide +kernel)

private def box36653_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram105_right.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15261526052653053a8a28582502150))).map Grid.toRows)
private def box36653_13_gram107_run0 : Option (Grid 11) := box36653_13_gram107_run0Rows.map Grid.ofRows
private theorem box36653_13_gram107_run0_eq : (box36653_13_gram105_right.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15261526052653053a8a28582502150)) = box36653_13_gram107_run0 := by decide +kernel

private def box36653_13_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram107_run0.bind (run row36653Orientation.signs 5 0x53a8a36153603160a685))).map Grid.toRows)
private def box36653_13_gram107_run8 : Option (Grid 11) := box36653_13_gram107_run8Rows.map Grid.ofRows
private theorem box36653_13_gram107_run8_eq : (box36653_13_gram107_run0.bind (run row36653Orientation.signs 5 0x53a8a36153603160a685)) = box36653_13_gram107_run8 := by decide +kernel

private theorem box36653_13_gram107_run : box36653_13_gram105_right.bind (run row36653Orientation.signs 13 0x53a8a36153603160a685a15261526052653053a8a28582502150) = box36653_13_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a36153603160a685a15261526052653053a8a28582502150 box36653_13_gram107_run0_eq (box36653_13_gram107_run8_eq)

def box36653_13_gram107 : Tree 11 := .close 13 0x53a8a36153603160a685a15261526052653053a8a28582502150
private theorem box36653_13_gram107_checked : box36653_13_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram107_run (by decide +kernel)

def box36653_13_gram105 : Tree 11 := .split 7 0x5321502131603120615221506520 5 8 (-150724620255938) box36653_13_gram106 box36653_13_gram107
private theorem box36653_13_gram105_checked : box36653_13_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram105_run box36653_13_gram105_left_eq box36653_13_gram105_right_eq box36653_13_gram106_checked box36653_13_gram107_checked

private def box36653_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram104_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_13_gram108_run0 : Option (Grid 11) := box36653_13_gram108_run0Rows.map Grid.ofRows
private theorem box36653_13_gram108_run0_eq : (box36653_13_gram104_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_13_gram108_run0 := by decide +kernel

private theorem box36653_13_gram108_run : box36653_13_gram104_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_13_gram108_run0 :=
  box36653_13_gram108_run0_eq

private def box36653_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram108_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram108_left : Option (Grid 11) := box36653_13_gram108_leftRows.map Grid.ofRows
private theorem box36653_13_gram108_left_eq : splitChild? row36653Orientation.signs box36653_13_gram108_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram108_left := by decide +kernel

private def box36653_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram108_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram108_right : Option (Grid 11) := box36653_13_gram108_rightRows.map Grid.ofRows
private theorem box36653_13_gram108_right_eq : splitChild? row36653Orientation.signs box36653_13_gram108_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram108_right := by decide +kernel

private def box36653_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram108_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580))).map Grid.toRows)
private def box36653_13_gram109_run0 : Option (Grid 11) := box36653_13_gram109_run0Rows.map Grid.ofRows
private theorem box36653_13_gram109_run0_eq : (box36653_13_gram108_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580)) = box36653_13_gram109_run0 := by decide +kernel

private theorem box36653_13_gram109_run : box36653_13_gram108_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580) = box36653_13_gram109_run0 :=
  box36653_13_gram109_run0_eq

private def box36653_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram109_run0 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram109_left : Option (Grid 11) := box36653_13_gram109_leftRows.map Grid.ofRows
private theorem box36653_13_gram109_left_eq : splitChild? row36653Orientation.signs box36653_13_gram109_run0 0 0 0 8 (175480232555112) false = box36653_13_gram109_left := by decide +kernel

private def box36653_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram109_run0 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram109_right : Option (Grid 11) := box36653_13_gram109_rightRows.map Grid.ofRows
private theorem box36653_13_gram109_right_eq : splitChild? row36653Orientation.signs box36653_13_gram109_run0 0 0 0 8 (175480232555112) true = box36653_13_gram109_right := by decide +kernel

private def box36653_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram109_left.bind (run row36653Orientation.signs 8 0xa083a052a3424286a285538164314380318081508210))).map Grid.toRows)
private def box36653_13_gram110_run0 : Option (Grid 11) := box36653_13_gram110_run0Rows.map Grid.ofRows
private theorem box36653_13_gram110_run0_eq : (box36653_13_gram109_left.bind (run row36653Orientation.signs 8 0xa083a052a3424286a285538164314380318081508210)) = box36653_13_gram110_run0 := by decide +kernel

private def box36653_13_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram110_run0.bind (run row36653Orientation.signs 3 0xa083a052a342))).map Grid.toRows)
private def box36653_13_gram110_run8 : Option (Grid 11) := box36653_13_gram110_run8Rows.map Grid.ofRows
private theorem box36653_13_gram110_run8_eq : (box36653_13_gram110_run0.bind (run row36653Orientation.signs 3 0xa083a052a342)) = box36653_13_gram110_run8 := by decide +kernel

private theorem box36653_13_gram110_run : box36653_13_gram109_left.bind (run row36653Orientation.signs 11 0xa083a052a3424286a285538164314380318081508210) = box36653_13_gram110_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa083a052a3424286a285538164314380318081508210 box36653_13_gram110_run0_eq (box36653_13_gram110_run8_eq)

private def box36653_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram110_run8 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram110_left : Option (Grid 11) := box36653_13_gram110_leftRows.map Grid.ofRows
private theorem box36653_13_gram110_left_eq : splitChild? row36653Orientation.signs box36653_13_gram110_run8 0 0 0 5 (76457783358413) false = box36653_13_gram110_left := by decide +kernel

private def box36653_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram110_run8 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram110_right : Option (Grid 11) := box36653_13_gram110_rightRows.map Grid.ofRows
private theorem box36653_13_gram110_right_eq : splitChild? row36653Orientation.signs box36653_13_gram110_run8 0 0 0 5 (76457783358413) true = box36653_13_gram110_right := by decide +kernel

private def box36653_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram110_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5a083a0526052a3424231318081502150))).map Grid.toRows)
private def box36653_13_gram111_run0 : Option (Grid 11) := box36653_13_gram111_run0Rows.map Grid.ofRows
private theorem box36653_13_gram111_run0_eq : (box36653_13_gram110_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5a083a0526052a3424231318081502150)) = box36653_13_gram111_run0 := by decide +kernel

private def box36653_13_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram111_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5))).map Grid.toRows)
private def box36653_13_gram111_run8 : Option (Grid 11) := box36653_13_gram111_run8Rows.map Grid.ofRows
private theorem box36653_13_gram111_run8_eq : (box36653_13_gram111_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5)) = box36653_13_gram111_run8 := by decide +kernel

private def box36653_13_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram111_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_13_gram111_run16 : Option (Grid 11) := box36653_13_gram111_run16Rows.map Grid.ofRows
private theorem box36653_13_gram111_run16_eq : (box36653_13_gram111_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_13_gram111_run16 := by decide +kernel

private theorem box36653_13_gram111_run : box36653_13_gram110_left.bind (run row36653Orientation.signs 17 0x6350653053a8a342438053604210321040a5a083a0526052a3424231318081502150) = box36653_13_gram111_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a8a342438053604210321040a5a083a0526052a3424231318081502150 box36653_13_gram111_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a8a342438053604210321040a5 box36653_13_gram111_run8_eq (box36653_13_gram111_run16_eq))

def box36653_13_gram111 : Tree 11 := .close 17 0x6350653053a8a342438053604210321040a5a083a0526052a3424231318081502150
private theorem box36653_13_gram111_checked : box36653_13_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram111_run (by decide +kernel)

private def box36653_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram110_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a685a05460526580))).map Grid.toRows)
private def box36653_13_gram112_run0 : Option (Grid 11) := box36653_13_gram112_run0Rows.map Grid.ofRows
private theorem box36653_13_gram112_run0_eq : (box36653_13_gram110_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a685a05460526580)) = box36653_13_gram112_run0 := by decide +kernel

private def box36653_13_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram112_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_13_gram112_run8 : Option (Grid 11) := box36653_13_gram112_run8Rows.map Grid.ofRows
private theorem box36653_13_gram112_run8_eq : (box36653_13_gram112_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_13_gram112_run8 := by decide +kernel

private theorem box36653_13_gram112_run : box36653_13_gram110_right.bind (run row36653Orientation.signs 9 0xa450541040a5a083a360a685a05460526580) = box36653_13_gram112_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a083a360a685a05460526580 box36653_13_gram112_run0_eq (box36653_13_gram112_run8_eq)

def box36653_13_gram112 : Tree 11 := .close 9 0xa450541040a5a083a360a685a05460526580
private theorem box36653_13_gram112_checked : box36653_13_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram112_run (by decide +kernel)

def box36653_13_gram110 : Tree 11 := .split 11 0xa083a052a3424286a285538164314380318081508210 0 5 (76457783358413) box36653_13_gram111 box36653_13_gram112
private theorem box36653_13_gram110_checked : box36653_13_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram110_run box36653_13_gram110_left_eq box36653_13_gram110_right_eq box36653_13_gram111_checked box36653_13_gram112_checked

private def box36653_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram109_right.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a8a0835381a361a086a685a185615260526580318081508130))).map Grid.toRows)
private def box36653_13_gram113_run0 : Option (Grid 11) := box36653_13_gram113_run0Rows.map Grid.ofRows
private theorem box36653_13_gram113_run0_eq : (box36653_13_gram109_right.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a8a0835381a361a086a685a185615260526580318081508130)) = box36653_13_gram113_run0 := by decide +kernel

private def box36653_13_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram113_run0.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a8a0835381a361a086))).map Grid.toRows)
private def box36653_13_gram113_run8 : Option (Grid 11) := box36653_13_gram113_run8Rows.map Grid.ofRows
private theorem box36653_13_gram113_run8_eq : (box36653_13_gram113_run0.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a8a0835381a361a086)) = box36653_13_gram113_run8 := by decide +kernel

private def box36653_13_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram113_run8.bind (run row36653Orientation.signs 5 0xa1535381a360a1603160))).map Grid.toRows)
private def box36653_13_gram113_run16 : Option (Grid 11) := box36653_13_gram113_run16Rows.map Grid.ofRows
private theorem box36653_13_gram113_run16_eq : (box36653_13_gram113_run8.bind (run row36653Orientation.signs 5 0xa1535381a360a1603160)) = box36653_13_gram113_run16 := by decide +kernel

private theorem box36653_13_gram113_run : box36653_13_gram109_right.bind (run row36653Orientation.signs 21 0xa1535381a360a1603160a650635053a860a8a0835381a361a086a685a185615260526580318081508130) = box36653_13_gram113_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa1535381a360a1603160a650635053a860a8a0835381a361a086a685a185615260526580318081508130 box36653_13_gram113_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa1535381a360a1603160a650635053a860a8a0835381a361a086 box36653_13_gram113_run8_eq (box36653_13_gram113_run16_eq))

def box36653_13_gram113 : Tree 11 := .close 21 0xa1535381a360a1603160a650635053a860a8a0835381a361a086a685a185615260526580318081508130
private theorem box36653_13_gram113_checked : box36653_13_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram109_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram113_run (by decide +kernel)

def box36653_13_gram109 : Tree 11 := .split 6 0x421054a882a5408561526580 0 8 (175480232555112) box36653_13_gram110 box36653_13_gram113
private theorem box36653_13_gram109_checked : box36653_13_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram108_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram109_run box36653_13_gram109_left_eq box36653_13_gram109_right_eq box36653_13_gram110_checked box36653_13_gram113_checked

private theorem box36653_13_gram114_run : box36653_13_gram108_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram108_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram108_right

private def box36653_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram108_right 0 0 0 8 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram114_left : Option (Grid 11) := box36653_13_gram114_leftRows.map Grid.ofRows
private theorem box36653_13_gram114_left_eq : splitChild? row36653Orientation.signs box36653_13_gram108_right 0 0 0 8 (175480232555112) false = box36653_13_gram114_left := by decide +kernel

private def box36653_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram108_right 0 0 0 8 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram114_right : Option (Grid 11) := box36653_13_gram114_rightRows.map Grid.ofRows
private theorem box36653_13_gram114_right_eq : splitChild? row36653Orientation.signs box36653_13_gram108_right 0 0 0 8 (175480232555112) true = box36653_13_gram114_right := by decide +kernel

private def box36653_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram114_left.bind (run row36653Orientation.signs 7 0x4380408343804083531031808150))).map Grid.toRows)
private def box36653_13_gram115_run0 : Option (Grid 11) := box36653_13_gram115_run0Rows.map Grid.ofRows
private theorem box36653_13_gram115_run0_eq : (box36653_13_gram114_left.bind (run row36653Orientation.signs 7 0x4380408343804083531031808150)) = box36653_13_gram115_run0 := by decide +kernel

private theorem box36653_13_gram115_run : box36653_13_gram114_left.bind (run row36653Orientation.signs 7 0x4380408343804083531031808150) = box36653_13_gram115_run0 :=
  box36653_13_gram115_run0_eq

private def box36653_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram115_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram115_left : Option (Grid 11) := box36653_13_gram115_leftRows.map Grid.ofRows
private theorem box36653_13_gram115_left_eq : splitChild? row36653Orientation.signs box36653_13_gram115_run0 0 0 0 5 (76457783358413) false = box36653_13_gram115_left := by decide +kernel

private def box36653_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram115_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram115_right : Option (Grid 11) := box36653_13_gram115_rightRows.map Grid.ofRows
private theorem box36653_13_gram115_right_eq : splitChild? row36653Orientation.signs box36653_13_gram115_run0 0 0 0 5 (76457783358413) true = box36653_13_gram115_right := by decide +kernel

private def box36653_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram115_left.bind (run row36653Orientation.signs 4 0x4210536021505310))).map Grid.toRows)
private def box36653_13_gram116_run0 : Option (Grid 11) := box36653_13_gram116_run0Rows.map Grid.ofRows
private theorem box36653_13_gram116_run0_eq : (box36653_13_gram115_left.bind (run row36653Orientation.signs 4 0x4210536021505310)) = box36653_13_gram116_run0 := by decide +kernel

private theorem box36653_13_gram116_run : box36653_13_gram115_left.bind (run row36653Orientation.signs 4 0x4210536021505310) = box36653_13_gram116_run0 :=
  box36653_13_gram116_run0_eq

private def box36653_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram116_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram116_left : Option (Grid 11) := box36653_13_gram116_leftRows.map Grid.ofRows
private theorem box36653_13_gram116_left_eq : splitChild? row36653Orientation.signs box36653_13_gram116_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram116_left := by decide +kernel

private def box36653_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram116_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram116_right : Option (Grid 11) := box36653_13_gram116_rightRows.map Grid.ofRows
private theorem box36653_13_gram116_right_eq : splitChild? row36653Orientation.signs box36653_13_gram116_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram116_right := by decide +kernel

private def box36653_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram116_left.bind (run row36653Orientation.signs 8 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a3423210a685a28565825380318082508150))).map Grid.toRows)
private def box36653_13_gram117_run0 : Option (Grid 11) := box36653_13_gram117_run0Rows.map Grid.ofRows
private theorem box36653_13_gram117_run0_eq : (box36653_13_gram116_left.bind (run row36653Orientation.signs 8 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a3423210a685a28565825380318082508150)) = box36653_13_gram117_run0 := by decide +kernel

private def box36653_13_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram117_run0.bind (run row36653Orientation.signs 8 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a342))).map Grid.toRows)
private def box36653_13_gram117_run8 : Option (Grid 11) := box36653_13_gram117_run8Rows.map Grid.ofRows
private theorem box36653_13_gram117_run8_eq : (box36653_13_gram117_run0.bind (run row36653Orientation.signs 8 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a342)) = box36653_13_gram117_run8 := by decide +kernel

private def box36653_13_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram117_run8.bind (run row36653Orientation.signs 8 0xa085a083508380638053a3424251543142315360))).map Grid.toRows)
private def box36653_13_gram117_run16 : Option (Grid 11) := box36653_13_gram117_run16Rows.map Grid.ofRows
private theorem box36653_13_gram117_run16_eq : (box36653_13_gram117_run8.bind (run row36653Orientation.signs 8 0xa085a083508380638053a3424251543142315360)) = box36653_13_gram117_run16 := by decide +kernel

private def box36653_13_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram117_run16.bind (run row36653Orientation.signs 2 0xa085a083))).map Grid.toRows)
private def box36653_13_gram117_run24 : Option (Grid 11) := box36653_13_gram117_run24Rows.map Grid.ofRows
private theorem box36653_13_gram117_run24_eq : (box36653_13_gram117_run16.bind (run row36653Orientation.signs 2 0xa085a083)) = box36653_13_gram117_run24 := by decide +kernel

private theorem box36653_13_gram117_run : box36653_13_gram116_left.bind (run row36653Orientation.signs 26 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a3423210a685a28565825380318082508150) = box36653_13_gram117_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a3423210a685a28565825380318082508150 box36653_13_gram117_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a342 box36653_13_gram117_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a083508380638053a3424251543142315360 box36653_13_gram117_run16_eq (box36653_13_gram117_run24_eq)))

def box36653_13_gram117 : Tree 11 := .close 26 0xa085a083508380638053a342425154314231536063503150653053a860a8a083a052a3423210a685a28565825380318082508150
private theorem box36653_13_gram117_checked : box36653_13_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram116_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram117_run (by decide +kernel)

private def box36653_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram116_right.bind (run row36653Orientation.signs 4 0x53a8a385538053a8))).map Grid.toRows)
private def box36653_13_gram118_run0 : Option (Grid 11) := box36653_13_gram118_run0Rows.map Grid.ofRows
private theorem box36653_13_gram118_run0_eq : (box36653_13_gram116_right.bind (run row36653Orientation.signs 4 0x53a8a385538053a8)) = box36653_13_gram118_run0 := by decide +kernel

private theorem box36653_13_gram118_run : box36653_13_gram116_right.bind (run row36653Orientation.signs 4 0x53a8a385538053a8) = box36653_13_gram118_run0 :=
  box36653_13_gram118_run0_eq

def box36653_13_gram118 : Tree 11 := .close 4 0x53a8a385538053a8
private theorem box36653_13_gram118_checked : box36653_13_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram118_run (by decide +kernel)

def box36653_13_gram116 : Tree 11 := .split 4 0x4210536021505310 5 8 (-125969007956764) box36653_13_gram117 box36653_13_gram118
private theorem box36653_13_gram116_checked : box36653_13_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram115_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram116_run box36653_13_gram116_left_eq box36653_13_gram116_right_eq box36653_13_gram117_checked box36653_13_gram118_checked

private def box36653_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram115_right.bind (run row36653Orientation.signs 4 0x5360821042102150))).map Grid.toRows)
private def box36653_13_gram119_run0 : Option (Grid 11) := box36653_13_gram119_run0Rows.map Grid.ofRows
private theorem box36653_13_gram119_run0_eq : (box36653_13_gram115_right.bind (run row36653Orientation.signs 4 0x5360821042102150)) = box36653_13_gram119_run0 := by decide +kernel

private theorem box36653_13_gram119_run : box36653_13_gram115_right.bind (run row36653Orientation.signs 4 0x5360821042102150) = box36653_13_gram119_run0 :=
  box36653_13_gram119_run0_eq

private def box36653_13_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram119_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram119_left : Option (Grid 11) := box36653_13_gram119_leftRows.map Grid.ofRows
private theorem box36653_13_gram119_left_eq : splitChild? row36653Orientation.signs box36653_13_gram119_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram119_left := by decide +kernel

private def box36653_13_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram119_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram119_right : Option (Grid 11) := box36653_13_gram119_rightRows.map Grid.ofRows
private theorem box36653_13_gram119_right_eq : splitChild? row36653Orientation.signs box36653_13_gram119_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram119_right := by decide +kernel

private def box36653_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram119_left.bind (run row36653Orientation.signs 8 0x53a8a3605360a6856052653053a8a083a052a342438032604210a285408560526580))).map Grid.toRows)
private def box36653_13_gram120_run0 : Option (Grid 11) := box36653_13_gram120_run0Rows.map Grid.ofRows
private theorem box36653_13_gram120_run0_eq : (box36653_13_gram119_left.bind (run row36653Orientation.signs 8 0x53a8a3605360a6856052653053a8a083a052a342438032604210a285408560526580)) = box36653_13_gram120_run0 := by decide +kernel

private def box36653_13_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram120_run0.bind (run row36653Orientation.signs 8 0x53a8a3605360a6856052653053a8a083a052))).map Grid.toRows)
private def box36653_13_gram120_run8 : Option (Grid 11) := box36653_13_gram120_run8Rows.map Grid.ofRows
private theorem box36653_13_gram120_run8_eq : (box36653_13_gram120_run0.bind (run row36653Orientation.signs 8 0x53a8a3605360a6856052653053a8a083a052)) = box36653_13_gram120_run8 := by decide +kernel

private def box36653_13_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram120_run8.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram120_run16 : Option (Grid 11) := box36653_13_gram120_run16Rows.map Grid.ofRows
private theorem box36653_13_gram120_run16_eq : (box36653_13_gram120_run8.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram120_run16 := by decide +kernel

private theorem box36653_13_gram120_run : box36653_13_gram119_left.bind (run row36653Orientation.signs 17 0x53a8a3605360a6856052653053a8a083a052a342438032604210a285408560526580) = box36653_13_gram120_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53a8a3605360a6856052653053a8a083a052a342438032604210a285408560526580 box36653_13_gram120_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53a8a3605360a6856052653053a8a083a052 box36653_13_gram120_run8_eq (box36653_13_gram120_run16_eq))

def box36653_13_gram120 : Tree 11 := .close 17 0x53a8a3605360a6856052653053a8a083a052a342438032604210a285408560526580
private theorem box36653_13_gram120_checked : box36653_13_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram119_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram120_run (by decide +kernel)

private def box36653_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram119_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_13_gram121_run0 : Option (Grid 11) := box36653_13_gram121_run0Rows.map Grid.ofRows
private theorem box36653_13_gram121_run0_eq : (box36653_13_gram119_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_13_gram121_run0 := by decide +kernel

private theorem box36653_13_gram121_run : box36653_13_gram119_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_13_gram121_run0 :=
  box36653_13_gram121_run0_eq

private def box36653_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram121_run0 0 0 0 5 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram121_left : Option (Grid 11) := box36653_13_gram121_leftRows.map Grid.ofRows
private theorem box36653_13_gram121_left_eq : splitChild? row36653Orientation.signs box36653_13_gram121_run0 0 0 0 5 (88835589508000) false = box36653_13_gram121_left := by decide +kernel

private def box36653_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram121_run0 0 0 0 5 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram121_right : Option (Grid 11) := box36653_13_gram121_rightRows.map Grid.ofRows
private theorem box36653_13_gram121_right_eq : splitChild? row36653Orientation.signs box36653_13_gram121_run0 0 0 0 5 (88835589508000) true = box36653_13_gram121_right := by decide +kernel

private def box36653_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150))).map Grid.toRows)
private def box36653_13_gram122_run0 : Option (Grid 11) := box36653_13_gram122_run0Rows.map Grid.ofRows
private theorem box36653_13_gram122_run0_eq : (box36653_13_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150)) = box36653_13_gram122_run0 := by decide +kernel

private theorem box36653_13_gram122_run : box36653_13_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150) = box36653_13_gram122_run0 :=
  box36653_13_gram122_run0_eq

def box36653_13_gram122 : Tree 11 := .close 8 0x853053a8a34242315380318081502150
private theorem box36653_13_gram122_checked : box36653_13_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram121_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram122_run (by decide +kernel)

private def box36653_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram121_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a32143808210a18540515380318081502150))).map Grid.toRows)
private def box36653_13_gram123_run0 : Option (Grid 11) := box36653_13_gram123_run0Rows.map Grid.ofRows
private theorem box36653_13_gram123_run0_eq : (box36653_13_gram121_right.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a32143808210a18540515380318081502150)) = box36653_13_gram123_run0 := by decide +kernel

private def box36653_13_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram123_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a321))).map Grid.toRows)
private def box36653_13_gram123_run8 : Option (Grid 11) := box36653_13_gram123_run8Rows.map Grid.ofRows
private theorem box36653_13_gram123_run8_eq : (box36653_13_gram123_run0.bind (run row36653Orientation.signs 8 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a321)) = box36653_13_gram123_run8 := by decide +kernel

private def box36653_13_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram123_run8.bind (run row36653Orientation.signs 7 0x30a880a5a085a354a054a0838053))).map Grid.toRows)
private def box36653_13_gram123_run16 : Option (Grid 11) := box36653_13_gram123_run16Rows.map Grid.ofRows
private theorem box36653_13_gram123_run16_eq : (box36653_13_gram123_run8.bind (run row36653Orientation.signs 7 0x30a880a5a085a354a054a0838053)) = box36653_13_gram123_run16 := by decide +kernel

private theorem box36653_13_gram123_run : box36653_13_gram121_right.bind (run row36653Orientation.signs 23 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a32143808210a18540515380318081502150) = box36653_13_gram123_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a32143808210a18540515380318081502150 box36653_13_gram123_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a321 box36653_13_gram123_run8_eq (box36653_13_gram123_run16_eq))

def box36653_13_gram123 : Tree 11 := .close 23 0x30a880a5a085a354a054a0838053a052a34254314231315053a8a285a32143808210a18540515380318081502150
private theorem box36653_13_gram123_checked : box36653_13_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram121_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram123_run (by decide +kernel)

def box36653_13_gram121 : Tree 11 := .split 1 0xa285 0 5 (88835589508000) box36653_13_gram122 box36653_13_gram123
private theorem box36653_13_gram121_checked : box36653_13_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram121_run box36653_13_gram121_left_eq box36653_13_gram121_right_eq box36653_13_gram122_checked box36653_13_gram123_checked

def box36653_13_gram119 : Tree 11 := .split 4 0x5360821042102150 5 8 (-125969007956764) box36653_13_gram120 box36653_13_gram121
private theorem box36653_13_gram119_checked : box36653_13_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram119_run box36653_13_gram119_left_eq box36653_13_gram119_right_eq box36653_13_gram120_checked box36653_13_gram121_checked

def box36653_13_gram115 : Tree 11 := .split 7 0x4380408343804083531031808150 0 5 (76457783358413) box36653_13_gram116 box36653_13_gram119
private theorem box36653_13_gram115_checked : box36653_13_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram114_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram115_run box36653_13_gram115_left_eq box36653_13_gram115_right_eq box36653_13_gram116_checked box36653_13_gram119_checked

private def box36653_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram114_right.bind (run row36653Orientation.signs 8 0x615253a8a34243804210408343804286a28540836582438053603260531082106083408331808130))).map Grid.toRows)
private def box36653_13_gram124_run0 : Option (Grid 11) := box36653_13_gram124_run0Rows.map Grid.ofRows
private theorem box36653_13_gram124_run0_eq : (box36653_13_gram114_right.bind (run row36653Orientation.signs 8 0x615253a8a34243804210408343804286a28540836582438053603260531082106083408331808130)) = box36653_13_gram124_run0 := by decide +kernel

private def box36653_13_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram124_run0.bind (run row36653Orientation.signs 8 0x615253a8a34243804210408343804286a285408365824380))).map Grid.toRows)
private def box36653_13_gram124_run8 : Option (Grid 11) := box36653_13_gram124_run8Rows.map Grid.ofRows
private theorem box36653_13_gram124_run8_eq : (box36653_13_gram124_run0.bind (run row36653Orientation.signs 8 0x615253a8a34243804210408343804286a285408365824380)) = box36653_13_gram124_run8 := by decide +kernel

private def box36653_13_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram124_run8.bind (run row36653Orientation.signs 4 0x615253a8a3424380))).map Grid.toRows)
private def box36653_13_gram124_run16 : Option (Grid 11) := box36653_13_gram124_run16Rows.map Grid.ofRows
private theorem box36653_13_gram124_run16_eq : (box36653_13_gram124_run8.bind (run row36653Orientation.signs 4 0x615253a8a3424380)) = box36653_13_gram124_run16 := by decide +kernel

private theorem box36653_13_gram124_run : box36653_13_gram114_right.bind (run row36653Orientation.signs 20 0x615253a8a34243804210408343804286a28540836582438053603260531082106083408331808130) = box36653_13_gram124_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x615253a8a34243804210408343804286a28540836582438053603260531082106083408331808130 box36653_13_gram124_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x615253a8a34243804210408343804286a285408365824380 box36653_13_gram124_run8_eq (box36653_13_gram124_run16_eq))

private def box36653_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram124_run16 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram124_left : Option (Grid 11) := box36653_13_gram124_leftRows.map Grid.ofRows
private theorem box36653_13_gram124_left_eq : splitChild? row36653Orientation.signs box36653_13_gram124_run16 0 0 0 5 (76457783358413) false = box36653_13_gram124_left := by decide +kernel

private def box36653_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram124_run16 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram124_right : Option (Grid 11) := box36653_13_gram124_rightRows.map Grid.ofRows
private theorem box36653_13_gram124_right_eq : splitChild? row36653Orientation.signs box36653_13_gram124_run16 0 0 0 5 (76457783358413) true = box36653_13_gram124_right := by decide +kernel

private def box36653_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram124_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543153603160635061506530))).map Grid.toRows)
private def box36653_13_gram125_run0 : Option (Grid 11) := box36653_13_gram125_run0Rows.map Grid.ofRows
private theorem box36653_13_gram125_run0_eq : (box36653_13_gram124_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543153603160635061506530)) = box36653_13_gram125_run0 := by decide +kernel

private def box36653_13_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram125_run0.bind (run row36653Orientation.signs 1 0x83a5))).map Grid.toRows)
private def box36653_13_gram125_run8 : Option (Grid 11) := box36653_13_gram125_run8Rows.map Grid.ofRows
private theorem box36653_13_gram125_run8_eq : (box36653_13_gram125_run0.bind (run row36653Orientation.signs 1 0x83a5)) = box36653_13_gram125_run8 := by decide +kernel

private theorem box36653_13_gram125_run : box36653_13_gram124_left.bind (run row36653Orientation.signs 9 0x83a5a385a354543153603160635061506530) = box36653_13_gram125_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x83a5a385a354543153603160635061506530 box36653_13_gram125_run0_eq (box36653_13_gram125_run8_eq)

def box36653_13_gram125 : Tree 11 := .close 9 0x83a5a385a354543153603160635061506530
private theorem box36653_13_gram125_checked : box36653_13_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram125_run (by decide +kernel)

private def box36653_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram124_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543143803150821040853180536081502150))).map Grid.toRows)
private def box36653_13_gram126_run0 : Option (Grid 11) := box36653_13_gram126_run0Rows.map Grid.ofRows
private theorem box36653_13_gram126_run0_eq : (box36653_13_gram124_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a342543143803150821040853180536081502150)) = box36653_13_gram126_run0 := by decide +kernel

private def box36653_13_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram126_run0.bind (run row36653Orientation.signs 6 0x532053a832a8a354a3425431))).map Grid.toRows)
private def box36653_13_gram126_run8 : Option (Grid 11) := box36653_13_gram126_run8Rows.map Grid.ofRows
private theorem box36653_13_gram126_run8_eq : (box36653_13_gram126_run0.bind (run row36653Orientation.signs 6 0x532053a832a8a354a3425431)) = box36653_13_gram126_run8 := by decide +kernel

private theorem box36653_13_gram126_run : box36653_13_gram124_right.bind (run row36653Orientation.signs 14 0x532053a832a8a354a342543143803150821040853180536081502150) = box36653_13_gram126_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x532053a832a8a354a342543143803150821040853180536081502150 box36653_13_gram126_run0_eq (box36653_13_gram126_run8_eq)

def box36653_13_gram126 : Tree 11 := .close 14 0x532053a832a8a354a342543143803150821040853180536081502150
private theorem box36653_13_gram126_checked : box36653_13_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram126_run (by decide +kernel)

def box36653_13_gram124 : Tree 11 := .split 20 0x615253a8a34243804210408343804286a28540836582438053603260531082106083408331808130 0 5 (76457783358413) box36653_13_gram125 box36653_13_gram126
private theorem box36653_13_gram124_checked : box36653_13_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram124_run box36653_13_gram124_left_eq box36653_13_gram124_right_eq box36653_13_gram125_checked box36653_13_gram126_checked

def box36653_13_gram114 : Tree 11 := .split 0 0x0 0 8 (175480232555112) box36653_13_gram115 box36653_13_gram124
private theorem box36653_13_gram114_checked : box36653_13_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram114_run box36653_13_gram114_left_eq box36653_13_gram114_right_eq box36653_13_gram115_checked box36653_13_gram124_checked

def box36653_13_gram108 : Tree 11 := .split 1 0x2150 5 8 (-150724620255938) box36653_13_gram109 box36653_13_gram114
private theorem box36653_13_gram108_checked : box36653_13_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram108_run box36653_13_gram108_left_eq box36653_13_gram108_right_eq box36653_13_gram109_checked box36653_13_gram114_checked

def box36653_13_gram104 : Tree 11 := .split 2 0x60838130 0 5 (51702171059239) box36653_13_gram105 box36653_13_gram108
private theorem box36653_13_gram104_checked : box36653_13_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram68_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram104_run box36653_13_gram104_left_eq box36653_13_gram104_right_eq box36653_13_gram105_checked box36653_13_gram108_checked

def box36653_13_gram68 : Tree 11 := .split 0 0x0 0 8 (150724620255937) box36653_13_gram69 box36653_13_gram104
theorem box36653_13_gram68_checked : box36653_13_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram68_run box36653_13_gram68_left_eq box36653_13_gram68_right_eq box36653_13_gram69_checked box36653_13_gram104_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram65_run : box36653_12_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram1_right

private def box36653_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_right 0 0 5 8 (-100388837219631) false).map Grid.toRows)
private def box36653_12_gram65_left : Option (Grid 11) := box36653_12_gram65_leftRows.map Grid.ofRows
private theorem box36653_12_gram65_left_eq : splitChild? row36653Orientation.signs box36653_12_gram1_right 0 0 5 8 (-100388837219631) false = box36653_12_gram65_left := by decide +kernel

private def box36653_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_right 0 0 5 8 (-100388837219631) true).map Grid.toRows)
private def box36653_12_gram65_right : Option (Grid 11) := box36653_12_gram65_rightRows.map Grid.ofRows
private theorem box36653_12_gram65_right_eq : splitChild? row36653Orientation.signs box36653_12_gram1_right 0 0 5 8 (-100388837219631) true = box36653_12_gram65_right := by decide +kernel

private theorem box36653_12_gram66_run : box36653_12_gram65_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram65_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram65_left

private def box36653_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram65_left 0 0 0 8 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram66_left : Option (Grid 11) := box36653_12_gram66_leftRows.map Grid.ofRows
private theorem box36653_12_gram66_left_eq : splitChild? row36653Orientation.signs box36653_12_gram65_left 0 0 0 8 (150097408503960) false = box36653_12_gram66_left := by decide +kernel

private def box36653_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram65_left 0 0 0 8 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram66_right : Option (Grid 11) := box36653_12_gram66_rightRows.map Grid.ofRows
private theorem box36653_12_gram66_right_eq : splitChild? row36653Orientation.signs box36653_12_gram65_left 0 0 0 8 (150097408503960) true = box36653_12_gram66_right := by decide +kernel

private def box36653_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram66_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram67_run0 : Option (Grid 11) := box36653_12_gram67_run0Rows.map Grid.ofRows
private theorem box36653_12_gram67_run0_eq : (box36653_12_gram66_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram67_run0 := by decide +kernel

private theorem box36653_12_gram67_run : box36653_12_gram66_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram67_run0 :=
  box36653_12_gram67_run0_eq

private def box36653_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram67_run0 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram67_left : Option (Grid 11) := box36653_12_gram67_leftRows.map Grid.ofRows
private theorem box36653_12_gram67_left_eq : splitChild? row36653Orientation.signs box36653_12_gram67_run0 0 0 0 5 (50680265935300) false = box36653_12_gram67_left := by decide +kernel

private def box36653_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram67_run0 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram67_right : Option (Grid 11) := box36653_12_gram67_rightRows.map Grid.ofRows
private theorem box36653_12_gram67_right_eq : splitChild? row36653Orientation.signs box36653_12_gram67_run0 0 0 0 5 (50680265935300) true = box36653_12_gram67_right := by decide +kernel

private def box36653_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram67_left.bind (run row36653Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box36653_12_gram68_run0 : Option (Grid 11) := box36653_12_gram68_run0Rows.map Grid.ofRows
private theorem box36653_12_gram68_run0_eq : (box36653_12_gram67_left.bind (run row36653Orientation.signs 6 0x502121505021215050212150)) = box36653_12_gram68_run0 := by decide +kernel

private theorem box36653_12_gram68_run : box36653_12_gram67_left.bind (run row36653Orientation.signs 6 0x502121505021215050212150) = box36653_12_gram68_run0 :=
  box36653_12_gram68_run0_eq

private def box36653_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram68_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram68_left : Option (Grid 11) := box36653_12_gram68_leftRows.map Grid.ofRows
private theorem box36653_12_gram68_left_eq : splitChild? row36653Orientation.signs box36653_12_gram68_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram68_left := by decide +kernel

private def box36653_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram68_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram68_right : Option (Grid 11) := box36653_12_gram68_rightRows.map Grid.ofRows
private theorem box36653_12_gram68_right_eq : splitChild? row36653Orientation.signs box36653_12_gram68_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram68_right := by decide +kernel

private def box36653_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram68_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a052a3424380421040a5a254a05242514210321054a8a2854081318081508210))).map Grid.toRows)
private def box36653_12_gram69_run0 : Option (Grid 11) := box36653_12_gram69_run0Rows.map Grid.ofRows
private theorem box36653_12_gram69_run0_eq : (box36653_12_gram68_left.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a052a3424380421040a5a254a05242514210321054a8a2854081318081508210)) = box36653_12_gram69_run0 := by decide +kernel

private def box36653_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram69_run0.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a052a3424380421040a5a254a0524251))).map Grid.toRows)
private def box36653_12_gram69_run8 : Option (Grid 11) := box36653_12_gram69_run8Rows.map Grid.ofRows
private theorem box36653_12_gram69_run8_eq : (box36653_12_gram69_run0.bind (run row36653Orientation.signs 8 0x50a880a5a054a083a052a3424380421040a5a254a0524251)) = box36653_12_gram69_run8 := by decide +kernel

private def box36653_12_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram69_run8.bind (run row36653Orientation.signs 4 0x50a880a5a054a083))).map Grid.toRows)
private def box36653_12_gram69_run16 : Option (Grid 11) := box36653_12_gram69_run16Rows.map Grid.ofRows
private theorem box36653_12_gram69_run16_eq : (box36653_12_gram69_run8.bind (run row36653Orientation.signs 4 0x50a880a5a054a083)) = box36653_12_gram69_run16 := by decide +kernel

private theorem box36653_12_gram69_run : box36653_12_gram68_left.bind (run row36653Orientation.signs 20 0x50a880a5a054a083a052a3424380421040a5a254a05242514210321054a8a2854081318081508210) = box36653_12_gram69_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50a880a5a054a083a052a3424380421040a5a254a05242514210321054a8a2854081318081508210 box36653_12_gram69_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x50a880a5a054a083a052a3424380421040a5a254a0524251 box36653_12_gram69_run8_eq (box36653_12_gram69_run16_eq))

def box36653_12_gram69 : Tree 11 := .close 20 0x50a880a5a054a083a052a3424380421040a5a254a05242514210321054a8a2854081318081508210
private theorem box36653_12_gram69_checked : box36653_12_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram69_run (by decide +kernel)

private def box36653_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram68_right.bind (run row36653Orientation.signs 5 0x53a8a285318082508150))).map Grid.toRows)
private def box36653_12_gram70_run0 : Option (Grid 11) := box36653_12_gram70_run0Rows.map Grid.ofRows
private theorem box36653_12_gram70_run0_eq : (box36653_12_gram68_right.bind (run row36653Orientation.signs 5 0x53a8a285318082508150)) = box36653_12_gram70_run0 := by decide +kernel

private theorem box36653_12_gram70_run : box36653_12_gram68_right.bind (run row36653Orientation.signs 5 0x53a8a285318082508150) = box36653_12_gram70_run0 :=
  box36653_12_gram70_run0_eq

private def box36653_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram70_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram70_left : Option (Grid 11) := box36653_12_gram70_leftRows.map Grid.ofRows
private theorem box36653_12_gram70_left_eq : splitChild? row36653Orientation.signs box36653_12_gram70_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram70_left := by decide +kernel

private def box36653_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram70_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram70_right : Option (Grid 11) := box36653_12_gram70_rightRows.map Grid.ofRows
private theorem box36653_12_gram70_right_eq : splitChild? row36653Orientation.signs box36653_12_gram70_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram70_right := by decide +kernel

private def box36653_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a052))).map Grid.toRows)
private def box36653_12_gram71_run0 : Option (Grid 11) := box36653_12_gram71_run0Rows.map Grid.ofRows
private theorem box36653_12_gram71_run0_eq : (box36653_12_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a052)) = box36653_12_gram71_run0 := by decide +kernel

private theorem box36653_12_gram71_run : box36653_12_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a052) = box36653_12_gram71_run0 :=
  box36653_12_gram71_run0_eq

def box36653_12_gram71 : Tree 11 := .close 3 0x80a5a085a052
private theorem box36653_12_gram71_checked : box36653_12_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram71_run (by decide +kernel)

private def box36653_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram70_right.bind (run row36653Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box36653_12_gram72_run0 : Option (Grid 11) := box36653_12_gram72_run0Rows.map Grid.ofRows
private theorem box36653_12_gram72_run0_eq : (box36653_12_gram70_right.bind (run row36653Orientation.signs 3 0x805353805310)) = box36653_12_gram72_run0 := by decide +kernel

private theorem box36653_12_gram72_run : box36653_12_gram70_right.bind (run row36653Orientation.signs 3 0x805353805310) = box36653_12_gram72_run0 :=
  box36653_12_gram72_run0_eq

def box36653_12_gram72 : Tree 11 := .close 3 0x805353805310
private theorem box36653_12_gram72_checked : box36653_12_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram72_run (by decide +kernel)

def box36653_12_gram70 : Tree 11 := .split 5 0x53a8a285318082508150 5 8 (-125243122861796) box36653_12_gram71 box36653_12_gram72
private theorem box36653_12_gram70_checked : box36653_12_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram70_run box36653_12_gram70_left_eq box36653_12_gram70_right_eq box36653_12_gram71_checked box36653_12_gram72_checked

def box36653_12_gram68 : Tree 11 := .split 6 0x502121505021215050212150 5 8 (-150097408503961) box36653_12_gram69 box36653_12_gram70
private theorem box36653_12_gram68_checked : box36653_12_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram68_run box36653_12_gram68_left_eq box36653_12_gram68_right_eq box36653_12_gram69_checked box36653_12_gram70_checked

private theorem box36653_12_gram73_run : box36653_12_gram67_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram67_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram67_right

private def box36653_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram67_right 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram73_left : Option (Grid 11) := box36653_12_gram73_leftRows.map Grid.ofRows
private theorem box36653_12_gram73_left_eq : splitChild? row36653Orientation.signs box36653_12_gram67_right 0 0 5 8 (-150097408503961) false = box36653_12_gram73_left := by decide +kernel

private def box36653_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram67_right 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram73_right : Option (Grid 11) := box36653_12_gram73_rightRows.map Grid.ofRows
private theorem box36653_12_gram73_right_eq : splitChild? row36653Orientation.signs box36653_12_gram67_right 0 0 5 8 (-150097408503961) true = box36653_12_gram73_right := by decide +kernel

private def box36653_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram73_left.bind (run row36653Orientation.signs 3 0xa15454a882a5))).map Grid.toRows)
private def box36653_12_gram74_run0 : Option (Grid 11) := box36653_12_gram74_run0Rows.map Grid.ofRows
private theorem box36653_12_gram74_run0_eq : (box36653_12_gram73_left.bind (run row36653Orientation.signs 3 0xa15454a882a5)) = box36653_12_gram74_run0 := by decide +kernel

private theorem box36653_12_gram74_run : box36653_12_gram73_left.bind (run row36653Orientation.signs 3 0xa15454a882a5) = box36653_12_gram74_run0 :=
  box36653_12_gram74_run0_eq

private def box36653_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram74_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram74_left : Option (Grid 11) := box36653_12_gram74_leftRows.map Grid.ofRows
private theorem box36653_12_gram74_left_eq : splitChild? row36653Orientation.signs box36653_12_gram74_run0 0 0 0 5 (75534551577465) false = box36653_12_gram74_left := by decide +kernel

private def box36653_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram74_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram74_right : Option (Grid 11) := box36653_12_gram74_rightRows.map Grid.ofRows
private theorem box36653_12_gram74_right_eq : splitChild? row36653Orientation.signs box36653_12_gram74_run0 0 0 0 5 (75534551577465) true = box36653_12_gram74_right := by decide +kernel

private def box36653_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram74_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_12_gram75_run0 : Option (Grid 11) := box36653_12_gram75_run0Rows.map Grid.ofRows
private theorem box36653_12_gram75_run0_eq : (box36653_12_gram74_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_12_gram75_run0 := by decide +kernel

private theorem box36653_12_gram75_run : box36653_12_gram74_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_12_gram75_run0 :=
  box36653_12_gram75_run0_eq

private def box36653_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram75_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram75_left : Option (Grid 11) := box36653_12_gram75_leftRows.map Grid.ofRows
private theorem box36653_12_gram75_left_eq : splitChild? row36653Orientation.signs box36653_12_gram75_run0 0 0 0 8 (125243122861795) false = box36653_12_gram75_left := by decide +kernel

private def box36653_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram75_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram75_right : Option (Grid 11) := box36653_12_gram75_rightRows.map Grid.ofRows
private theorem box36653_12_gram75_right_eq : splitChild? row36653Orientation.signs box36653_12_gram75_run0 0 0 0 8 (125243122861795) true = box36653_12_gram75_right := by decide +kernel

private def box36653_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram75_left.bind (run row36653Orientation.signs 8 0x50a880a550a4a054a083a052a34243804210321040a5a285a083318081508210))).map Grid.toRows)
private def box36653_12_gram76_run0 : Option (Grid 11) := box36653_12_gram76_run0Rows.map Grid.ofRows
private theorem box36653_12_gram76_run0_eq : (box36653_12_gram75_left.bind (run row36653Orientation.signs 8 0x50a880a550a4a054a083a052a34243804210321040a5a285a083318081508210)) = box36653_12_gram76_run0 := by decide +kernel

private def box36653_12_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram76_run0.bind (run row36653Orientation.signs 8 0x50a880a550a4a054a083a052a3424380))).map Grid.toRows)
private def box36653_12_gram76_run8 : Option (Grid 11) := box36653_12_gram76_run8Rows.map Grid.ofRows
private theorem box36653_12_gram76_run8_eq : (box36653_12_gram76_run0.bind (run row36653Orientation.signs 8 0x50a880a550a4a054a083a052a3424380)) = box36653_12_gram76_run8 := by decide +kernel

private theorem box36653_12_gram76_run : box36653_12_gram75_left.bind (run row36653Orientation.signs 16 0x50a880a550a4a054a083a052a34243804210321040a5a285a083318081508210) = box36653_12_gram76_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x50a880a550a4a054a083a052a34243804210321040a5a285a083318081508210 box36653_12_gram76_run0_eq (box36653_12_gram76_run8_eq)

def box36653_12_gram76 : Tree 11 := .close 16 0x50a880a550a4a054a083a052a34243804210321040a5a285a083318081508210
private theorem box36653_12_gram76_checked : box36653_12_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram76_run (by decide +kernel)

private def box36653_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram75_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210))).map Grid.toRows)
private def box36653_12_gram77_run0 : Option (Grid 11) := box36653_12_gram77_run0Rows.map Grid.ofRows
private theorem box36653_12_gram77_run0_eq : (box36653_12_gram75_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210)) = box36653_12_gram77_run0 := by decide +kernel

private theorem box36653_12_gram77_run : box36653_12_gram75_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210) = box36653_12_gram77_run0 :=
  box36653_12_gram77_run0_eq

private def box36653_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram77_run0 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram77_left : Option (Grid 11) := box36653_12_gram77_leftRows.map Grid.ofRows
private theorem box36653_12_gram77_left_eq : splitChild? row36653Orientation.signs box36653_12_gram77_run0 0 0 5 8 (-174951694146126) false = box36653_12_gram77_left := by decide +kernel

private def box36653_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram77_run0 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram77_right : Option (Grid 11) := box36653_12_gram77_rightRows.map Grid.ofRows
private theorem box36653_12_gram77_right_eq : splitChild? row36653Orientation.signs box36653_12_gram77_run0 0 0 5 8 (-174951694146126) true = box36653_12_gram77_right := by decide +kernel

private def box36653_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram77_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580))).map Grid.toRows)
private def box36653_12_gram78_run0 : Option (Grid 11) := box36653_12_gram78_run0Rows.map Grid.ofRows
private theorem box36653_12_gram78_run0_eq : (box36653_12_gram77_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580)) = box36653_12_gram78_run0 := by decide +kernel

private theorem box36653_12_gram78_run : box36653_12_gram77_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580) = box36653_12_gram78_run0 :=
  box36653_12_gram78_run0_eq

def box36653_12_gram78 : Tree 11 := .close 7 0xa054a083a36154a8a68561526580
private theorem box36653_12_gram78_checked : box36653_12_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram78_run (by decide +kernel)

private def box36653_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram77_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285))).map Grid.toRows)
private def box36653_12_gram79_run0 : Option (Grid 11) := box36653_12_gram79_run0Rows.map Grid.ofRows
private theorem box36653_12_gram79_run0_eq : (box36653_12_gram77_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285)) = box36653_12_gram79_run0 := by decide +kernel

private def box36653_12_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram79_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram79_run8 : Option (Grid 11) := box36653_12_gram79_run8Rows.map Grid.ofRows
private theorem box36653_12_gram79_run8_eq : (box36653_12_gram79_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram79_run8 := by decide +kernel

private theorem box36653_12_gram79_run : box36653_12_gram77_right.bind (run row36653Orientation.signs 9 0xa083a342421040a5a054a083a052a342a285) = box36653_12_gram79_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a342421040a5a054a083a052a342a285 box36653_12_gram79_run0_eq (box36653_12_gram79_run8_eq)

def box36653_12_gram79 : Tree 11 := .close 9 0xa083a342421040a5a054a083a052a342a285
private theorem box36653_12_gram79_checked : box36653_12_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram79_run (by decide +kernel)

def box36653_12_gram77 : Tree 11 := .split 7 0x4380421032104081318081508210 5 8 (-174951694146126) box36653_12_gram78 box36653_12_gram79
private theorem box36653_12_gram77_checked : box36653_12_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram75_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram77_run box36653_12_gram77_left_eq box36653_12_gram77_right_eq box36653_12_gram78_checked box36653_12_gram79_checked

def box36653_12_gram75 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (125243122861795) box36653_12_gram76 box36653_12_gram77
private theorem box36653_12_gram75_checked : box36653_12_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram75_run box36653_12_gram75_left_eq box36653_12_gram75_right_eq box36653_12_gram76_checked box36653_12_gram77_checked

private def box36653_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram74_right.bind (run row36653Orientation.signs 5 0x32605310318081502150))).map Grid.toRows)
private def box36653_12_gram80_run0 : Option (Grid 11) := box36653_12_gram80_run0Rows.map Grid.ofRows
private theorem box36653_12_gram80_run0_eq : (box36653_12_gram74_right.bind (run row36653Orientation.signs 5 0x32605310318081502150)) = box36653_12_gram80_run0 := by decide +kernel

private theorem box36653_12_gram80_run : box36653_12_gram74_right.bind (run row36653Orientation.signs 5 0x32605310318081502150) = box36653_12_gram80_run0 :=
  box36653_12_gram80_run0_eq

private def box36653_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram80_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram80_left : Option (Grid 11) := box36653_12_gram80_leftRows.map Grid.ofRows
private theorem box36653_12_gram80_left_eq : splitChild? row36653Orientation.signs box36653_12_gram80_run0 0 0 0 8 (125243122861795) false = box36653_12_gram80_left := by decide +kernel

private def box36653_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram80_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram80_right : Option (Grid 11) := box36653_12_gram80_rightRows.map Grid.ofRows
private theorem box36653_12_gram80_right_eq : splitChild? row36653Orientation.signs box36653_12_gram80_run0 0 0 0 8 (125243122861795) true = box36653_12_gram80_right := by decide +kernel

private def box36653_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram80_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_12_gram81_run0 : Option (Grid 11) := box36653_12_gram81_run0Rows.map Grid.ofRows
private theorem box36653_12_gram81_run0_eq : (box36653_12_gram80_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_12_gram81_run0 := by decide +kernel

private theorem box36653_12_gram81_run : box36653_12_gram80_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_12_gram81_run0 :=
  box36653_12_gram81_run0_eq

private def box36653_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram81_run0 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram81_left : Option (Grid 11) := box36653_12_gram81_leftRows.map Grid.ofRows
private theorem box36653_12_gram81_left_eq : splitChild? row36653Orientation.signs box36653_12_gram81_run0 0 0 5 8 (-174951694146126) false = box36653_12_gram81_left := by decide +kernel

private def box36653_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram81_run0 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram81_right : Option (Grid 11) := box36653_12_gram81_rightRows.map Grid.ofRows
private theorem box36653_12_gram81_right_eq : splitChild? row36653Orientation.signs box36653_12_gram81_run0 0 0 5 8 (-174951694146126) true = box36653_12_gram81_right := by decide +kernel

private def box36653_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram81_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8))).map Grid.toRows)
private def box36653_12_gram82_run0 : Option (Grid 11) := box36653_12_gram82_run0Rows.map Grid.ofRows
private theorem box36653_12_gram82_run0_eq : (box36653_12_gram81_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8)) = box36653_12_gram82_run0 := by decide +kernel

private theorem box36653_12_gram82_run : box36653_12_gram81_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8) = box36653_12_gram82_run0 :=
  box36653_12_gram82_run0_eq

def box36653_12_gram82 : Tree 11 := .close 7 0xa083a360a685a054605265a854a8
private theorem box36653_12_gram82_checked : box36653_12_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram82_run (by decide +kernel)

private def box36653_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram81_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a32131803260a25081502150a12050a8a0836052a321a12065a8a285a085))).map Grid.toRows)
private def box36653_12_gram83_run0 : Option (Grid 11) := box36653_12_gram83_run0Rows.map Grid.ofRows
private theorem box36653_12_gram83_run0_eq : (box36653_12_gram81_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a32131803260a25081502150a12050a8a0836052a321a12065a8a285a085)) = box36653_12_gram83_run0 := by decide +kernel

private def box36653_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram83_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a32131803260a25081502150a120))).map Grid.toRows)
private def box36653_12_gram83_run8 : Option (Grid 11) := box36653_12_gram83_run8Rows.map Grid.ofRows
private theorem box36653_12_gram83_run8_eq : (box36653_12_gram83_run0.bind (run row36653Orientation.signs 8 0x50a880a5a085a083a32131803260a25081502150a120)) = box36653_12_gram83_run8 := by decide +kernel

private def box36653_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram83_run8.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_12_gram83_run16 : Option (Grid 11) := box36653_12_gram83_run16Rows.map Grid.ofRows
private theorem box36653_12_gram83_run16_eq : (box36653_12_gram83_run8.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_12_gram83_run16 := by decide +kernel

private theorem box36653_12_gram83_run : box36653_12_gram81_right.bind (run row36653Orientation.signs 19 0x50a880a5a085a083a32131803260a25081502150a12050a8a0836052a321a12065a8a285a085) = box36653_12_gram83_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x50a880a5a085a083a32131803260a25081502150a12050a8a0836052a321a12065a8a285a085 box36653_12_gram83_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50a880a5a085a083a32131803260a25081502150a120 box36653_12_gram83_run8_eq (box36653_12_gram83_run16_eq))

def box36653_12_gram83 : Tree 11 := .close 19 0x50a880a5a085a083a32131803260a25081502150a12050a8a0836052a321a12065a8a285a085
private theorem box36653_12_gram83_checked : box36653_12_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram83_run (by decide +kernel)

def box36653_12_gram81 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-174951694146126) box36653_12_gram82 box36653_12_gram83
private theorem box36653_12_gram81_checked : box36653_12_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram81_run box36653_12_gram81_left_eq box36653_12_gram81_right_eq box36653_12_gram82_checked box36653_12_gram83_checked

private def box36653_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram80_right.bind (run row36653Orientation.signs 8 0xa052438053604210a2854085605265808210))).map Grid.toRows)
private def box36653_12_gram84_run0 : Option (Grid 11) := box36653_12_gram84_run0Rows.map Grid.ofRows
private theorem box36653_12_gram84_run0_eq : (box36653_12_gram80_right.bind (run row36653Orientation.signs 8 0xa052438053604210a2854085605265808210)) = box36653_12_gram84_run0 := by decide +kernel

private def box36653_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram84_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_12_gram84_run8 : Option (Grid 11) := box36653_12_gram84_run8Rows.map Grid.ofRows
private theorem box36653_12_gram84_run8_eq : (box36653_12_gram84_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_12_gram84_run8 := by decide +kernel

private theorem box36653_12_gram84_run : box36653_12_gram80_right.bind (run row36653Orientation.signs 9 0xa052438053604210a2854085605265808210) = box36653_12_gram84_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052438053604210a2854085605265808210 box36653_12_gram84_run0_eq (box36653_12_gram84_run8_eq)

private def box36653_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram84_run8 0 0 5 8 (-174951694146126) false).map Grid.toRows)
private def box36653_12_gram84_left : Option (Grid 11) := box36653_12_gram84_leftRows.map Grid.ofRows
private theorem box36653_12_gram84_left_eq : splitChild? row36653Orientation.signs box36653_12_gram84_run8 0 0 5 8 (-174951694146126) false = box36653_12_gram84_left := by decide +kernel

private def box36653_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram84_run8 0 0 5 8 (-174951694146126) true).map Grid.toRows)
private def box36653_12_gram84_right : Option (Grid 11) := box36653_12_gram84_rightRows.map Grid.ofRows
private theorem box36653_12_gram84_right_eq : splitChild? row36653Orientation.signs box36653_12_gram84_run8 0 0 5 8 (-174951694146126) true = box36653_12_gram84_right := by decide +kernel

private def box36653_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram84_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580))).map Grid.toRows)
private def box36653_12_gram85_run0 : Option (Grid 11) := box36653_12_gram85_run0Rows.map Grid.ofRows
private theorem box36653_12_gram85_run0_eq : (box36653_12_gram84_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580)) = box36653_12_gram85_run0 := by decide +kernel

private theorem box36653_12_gram85_run : box36653_12_gram84_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580) = box36653_12_gram85_run0 :=
  box36653_12_gram85_run0_eq

def box36653_12_gram85 : Tree 11 := .close 7 0xa054a083a36054a8a68560526580
private theorem box36653_12_gram85_checked : box36653_12_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram85_run (by decide +kernel)

private def box36653_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram84_right.bind (run row36653Orientation.signs 8 0x325053a832a850a4a083a380a360541040a5a083a3424286a05464a2a05264a8a685a285))).map Grid.toRows)
private def box36653_12_gram86_run0 : Option (Grid 11) := box36653_12_gram86_run0Rows.map Grid.ofRows
private theorem box36653_12_gram86_run0_eq : (box36653_12_gram84_right.bind (run row36653Orientation.signs 8 0x325053a832a850a4a083a380a360541040a5a083a3424286a05464a2a05264a8a685a285)) = box36653_12_gram86_run0 := by decide +kernel

private def box36653_12_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram86_run0.bind (run row36653Orientation.signs 8 0x325053a832a850a4a083a380a360541040a5a083))).map Grid.toRows)
private def box36653_12_gram86_run8 : Option (Grid 11) := box36653_12_gram86_run8Rows.map Grid.ofRows
private theorem box36653_12_gram86_run8_eq : (box36653_12_gram86_run0.bind (run row36653Orientation.signs 8 0x325053a832a850a4a083a380a360541040a5a083)) = box36653_12_gram86_run8 := by decide +kernel

private def box36653_12_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram86_run8.bind (run row36653Orientation.signs 2 0x325053a8))).map Grid.toRows)
private def box36653_12_gram86_run16 : Option (Grid 11) := box36653_12_gram86_run16Rows.map Grid.ofRows
private theorem box36653_12_gram86_run16_eq : (box36653_12_gram86_run8.bind (run row36653Orientation.signs 2 0x325053a8)) = box36653_12_gram86_run16 := by decide +kernel

private theorem box36653_12_gram86_run : box36653_12_gram84_right.bind (run row36653Orientation.signs 18 0x325053a832a850a4a083a380a360541040a5a083a3424286a05464a2a05264a8a685a285) = box36653_12_gram86_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x325053a832a850a4a083a380a360541040a5a083a3424286a05464a2a05264a8a685a285 box36653_12_gram86_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x325053a832a850a4a083a380a360541040a5a083 box36653_12_gram86_run8_eq (box36653_12_gram86_run16_eq))

def box36653_12_gram86 : Tree 11 := .close 18 0x325053a832a850a4a083a380a360541040a5a083a3424286a05464a2a05264a8a685a285
private theorem box36653_12_gram86_checked : box36653_12_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram86_run (by decide +kernel)

def box36653_12_gram84 : Tree 11 := .split 9 0xa052438053604210a2854085605265808210 5 8 (-174951694146126) box36653_12_gram85 box36653_12_gram86
private theorem box36653_12_gram84_checked : box36653_12_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram84_run box36653_12_gram84_left_eq box36653_12_gram84_right_eq box36653_12_gram85_checked box36653_12_gram86_checked

def box36653_12_gram80 : Tree 11 := .split 5 0x32605310318081502150 0 8 (125243122861795) box36653_12_gram81 box36653_12_gram84
private theorem box36653_12_gram80_checked : box36653_12_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram74_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram80_run box36653_12_gram80_left_eq box36653_12_gram80_right_eq box36653_12_gram81_checked box36653_12_gram84_checked

def box36653_12_gram74 : Tree 11 := .split 3 0xa15454a882a5 0 5 (75534551577465) box36653_12_gram75 box36653_12_gram80
private theorem box36653_12_gram74_checked : box36653_12_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram74_run box36653_12_gram74_left_eq box36653_12_gram74_right_eq box36653_12_gram75_checked box36653_12_gram80_checked

private def box36653_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram73_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram87_run0 : Option (Grid 11) := box36653_12_gram87_run0Rows.map Grid.ofRows
private theorem box36653_12_gram87_run0_eq : (box36653_12_gram73_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram87_run0 := by decide +kernel

private theorem box36653_12_gram87_run : box36653_12_gram73_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram87_run0 :=
  box36653_12_gram87_run0_eq

private def box36653_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram87_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram87_left : Option (Grid 11) := box36653_12_gram87_leftRows.map Grid.ofRows
private theorem box36653_12_gram87_left_eq : splitChild? row36653Orientation.signs box36653_12_gram87_run0 0 0 0 5 (75534551577465) false = box36653_12_gram87_left := by decide +kernel

private def box36653_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram87_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram87_right : Option (Grid 11) := box36653_12_gram87_rightRows.map Grid.ofRows
private theorem box36653_12_gram87_right_eq : splitChild? row36653Orientation.signs box36653_12_gram87_run0 0 0 0 5 (75534551577465) true = box36653_12_gram87_right := by decide +kernel

private theorem box36653_12_gram88_run : box36653_12_gram87_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram87_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram87_left

private def box36653_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram87_left 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram88_left : Option (Grid 11) := box36653_12_gram88_leftRows.map Grid.ofRows
private theorem box36653_12_gram88_left_eq : splitChild? row36653Orientation.signs box36653_12_gram87_left 0 0 0 8 (125243122861795) false = box36653_12_gram88_left := by decide +kernel

private def box36653_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram87_left 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram88_right : Option (Grid 11) := box36653_12_gram88_rightRows.map Grid.ofRows
private theorem box36653_12_gram88_right_eq : splitChild? row36653Orientation.signs box36653_12_gram87_left 0 0 0 8 (125243122861795) true = box36653_12_gram88_right := by decide +kernel

private def box36653_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram88_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a05253808530a285508353805310318082508150))).map Grid.toRows)
private def box36653_12_gram89_run0 : Option (Grid 11) := box36653_12_gram89_run0Rows.map Grid.ofRows
private theorem box36653_12_gram89_run0_eq : (box36653_12_gram88_left.bind (run row36653Orientation.signs 8 0x30a5a385a085a05253808530a285508353805310318082508150)) = box36653_12_gram89_run0 := by decide +kernel

private def box36653_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram89_run0.bind (run row36653Orientation.signs 5 0x30a5a385a085a0525380))).map Grid.toRows)
private def box36653_12_gram89_run8 : Option (Grid 11) := box36653_12_gram89_run8Rows.map Grid.ofRows
private theorem box36653_12_gram89_run8_eq : (box36653_12_gram89_run0.bind (run row36653Orientation.signs 5 0x30a5a385a085a0525380)) = box36653_12_gram89_run8 := by decide +kernel

private theorem box36653_12_gram89_run : box36653_12_gram88_left.bind (run row36653Orientation.signs 13 0x30a5a385a085a05253808530a285508353805310318082508150) = box36653_12_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x30a5a385a085a05253808530a285508353805310318082508150 box36653_12_gram89_run0_eq (box36653_12_gram89_run8_eq)

def box36653_12_gram89 : Tree 11 := .close 13 0x30a5a385a085a05253808530a285508353805310318082508150
private theorem box36653_12_gram89_checked : box36653_12_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram89_run (by decide +kernel)

private def box36653_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram88_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_12_gram90_run0 : Option (Grid 11) := box36653_12_gram90_run0Rows.map Grid.ofRows
private theorem box36653_12_gram90_run0_eq : (box36653_12_gram88_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_12_gram90_run0 := by decide +kernel

private theorem box36653_12_gram90_run : box36653_12_gram88_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_12_gram90_run0 :=
  box36653_12_gram90_run0_eq

private def box36653_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram90_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram90_left : Option (Grid 11) := box36653_12_gram90_leftRows.map Grid.ofRows
private theorem box36653_12_gram90_left_eq : splitChild? row36653Orientation.signs box36653_12_gram90_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram90_left := by decide +kernel

private def box36653_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram90_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram90_right : Option (Grid 11) := box36653_12_gram90_rightRows.map Grid.ofRows
private theorem box36653_12_gram90_right_eq : splitChild? row36653Orientation.signs box36653_12_gram90_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram90_right := by decide +kernel

private def box36653_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram90_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_12_gram91_run0 : Option (Grid 11) := box36653_12_gram91_run0Rows.map Grid.ofRows
private theorem box36653_12_gram91_run0_eq : (box36653_12_gram90_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_12_gram91_run0 := by decide +kernel

private theorem box36653_12_gram91_run : box36653_12_gram90_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_12_gram91_run0 :=
  box36653_12_gram91_run0_eq

def box36653_12_gram91 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_12_gram91_checked : box36653_12_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram90_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram91_run (by decide +kernel)

private def box36653_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram90_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_12_gram92_run0 : Option (Grid 11) := box36653_12_gram92_run0Rows.map Grid.ofRows
private theorem box36653_12_gram92_run0_eq : (box36653_12_gram90_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_12_gram92_run0 := by decide +kernel

private theorem box36653_12_gram92_run : box36653_12_gram90_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_12_gram92_run0 :=
  box36653_12_gram92_run0_eq

def box36653_12_gram92 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_12_gram92_checked : box36653_12_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram90_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram92_run (by decide +kernel)

def box36653_12_gram90 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-125243122861796) box36653_12_gram91 box36653_12_gram92
private theorem box36653_12_gram90_checked : box36653_12_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram88_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram90_run box36653_12_gram90_left_eq box36653_12_gram90_right_eq box36653_12_gram91_checked box36653_12_gram92_checked

def box36653_12_gram88 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram89 box36653_12_gram90
private theorem box36653_12_gram88_checked : box36653_12_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram88_run box36653_12_gram88_left_eq box36653_12_gram88_right_eq box36653_12_gram89_checked box36653_12_gram90_checked

private def box36653_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram87_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram93_run0 : Option (Grid 11) := box36653_12_gram93_run0Rows.map Grid.ofRows
private theorem box36653_12_gram93_run0_eq : (box36653_12_gram87_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram93_run0 := by decide +kernel

private theorem box36653_12_gram93_run : box36653_12_gram87_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram93_run0 :=
  box36653_12_gram93_run0_eq

private def box36653_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram93_run0 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram93_left : Option (Grid 11) := box36653_12_gram93_leftRows.map Grid.ofRows
private theorem box36653_12_gram93_left_eq : splitChild? row36653Orientation.signs box36653_12_gram93_run0 0 0 0 8 (125243122861795) false = box36653_12_gram93_left := by decide +kernel

private def box36653_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram93_run0 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram93_right : Option (Grid 11) := box36653_12_gram93_rightRows.map Grid.ofRows
private theorem box36653_12_gram93_right_eq : splitChild? row36653Orientation.signs box36653_12_gram93_run0 0 0 0 8 (125243122861795) true = box36653_12_gram93_right := by decide +kernel

private def box36653_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram93_left.bind (run row36653Orientation.signs 8 0xa0525310a285a0833180825081508210))).map Grid.toRows)
private def box36653_12_gram94_run0 : Option (Grid 11) := box36653_12_gram94_run0Rows.map Grid.ofRows
private theorem box36653_12_gram94_run0_eq : (box36653_12_gram93_left.bind (run row36653Orientation.signs 8 0xa0525310a285a0833180825081508210)) = box36653_12_gram94_run0 := by decide +kernel

private theorem box36653_12_gram94_run : box36653_12_gram93_left.bind (run row36653Orientation.signs 8 0xa0525310a285a0833180825081508210) = box36653_12_gram94_run0 :=
  box36653_12_gram94_run0_eq

private def box36653_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram94_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram94_left : Option (Grid 11) := box36653_12_gram94_leftRows.map Grid.ofRows
private theorem box36653_12_gram94_left_eq : splitChild? row36653Orientation.signs box36653_12_gram94_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram94_left := by decide +kernel

private def box36653_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram94_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram94_right : Option (Grid 11) := box36653_12_gram94_rightRows.map Grid.ofRows
private theorem box36653_12_gram94_right_eq : splitChild? row36653Orientation.signs box36653_12_gram94_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram94_right := by decide +kernel

private def box36653_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram94_left.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a0528210a285))).map Grid.toRows)
private def box36653_12_gram95_run0 : Option (Grid 11) := box36653_12_gram95_run0Rows.map Grid.ofRows
private theorem box36653_12_gram95_run0_eq : (box36653_12_gram94_left.bind (run row36653Orientation.signs 8 0xa083a321a180318081502150a12050a8a285a085a0528210a285)) = box36653_12_gram95_run0 := by decide +kernel

private def box36653_12_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram95_run0.bind (run row36653Orientation.signs 5 0xa083a321a18031808150))).map Grid.toRows)
private def box36653_12_gram95_run8 : Option (Grid 11) := box36653_12_gram95_run8Rows.map Grid.ofRows
private theorem box36653_12_gram95_run8_eq : (box36653_12_gram95_run0.bind (run row36653Orientation.signs 5 0xa083a321a18031808150)) = box36653_12_gram95_run8 := by decide +kernel

private theorem box36653_12_gram95_run : box36653_12_gram94_left.bind (run row36653Orientation.signs 13 0xa083a321a180318081502150a12050a8a285a085a0528210a285) = box36653_12_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a321a180318081502150a12050a8a285a085a0528210a285 box36653_12_gram95_run0_eq (box36653_12_gram95_run8_eq)

def box36653_12_gram95 : Tree 11 := .close 13 0xa083a321a180318081502150a12050a8a285a085a0528210a285
private theorem box36653_12_gram95_checked : box36653_12_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram95_run (by decide +kernel)

private def box36653_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram94_right.bind (run row36653Orientation.signs 5 0xa380a35080a5a0855380))).map Grid.toRows)
private def box36653_12_gram96_run0 : Option (Grid 11) := box36653_12_gram96_run0Rows.map Grid.ofRows
private theorem box36653_12_gram96_run0_eq : (box36653_12_gram94_right.bind (run row36653Orientation.signs 5 0xa380a35080a5a0855380)) = box36653_12_gram96_run0 := by decide +kernel

private theorem box36653_12_gram96_run : box36653_12_gram94_right.bind (run row36653Orientation.signs 5 0xa380a35080a5a0855380) = box36653_12_gram96_run0 :=
  box36653_12_gram96_run0_eq

def box36653_12_gram96 : Tree 11 := .close 5 0xa380a35080a5a0855380
private theorem box36653_12_gram96_checked : box36653_12_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram96_run (by decide +kernel)

def box36653_12_gram94 : Tree 11 := .split 8 0xa0525310a285a0833180825081508210 5 8 (-125243122861796) box36653_12_gram95 box36653_12_gram96
private theorem box36653_12_gram94_checked : box36653_12_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram94_run box36653_12_gram94_left_eq box36653_12_gram94_right_eq box36653_12_gram95_checked box36653_12_gram96_checked

private def box36653_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram93_right.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_12_gram97_run0 : Option (Grid 11) := box36653_12_gram97_run0Rows.map Grid.ofRows
private theorem box36653_12_gram97_run0_eq : (box36653_12_gram93_right.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_12_gram97_run0 := by decide +kernel

private theorem box36653_12_gram97_run : box36653_12_gram93_right.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_12_gram97_run0 :=
  box36653_12_gram97_run0_eq

private def box36653_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram97_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram97_left : Option (Grid 11) := box36653_12_gram97_leftRows.map Grid.ofRows
private theorem box36653_12_gram97_left_eq : splitChild? row36653Orientation.signs box36653_12_gram97_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram97_left := by decide +kernel

private def box36653_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram97_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram97_right : Option (Grid 11) := box36653_12_gram97_rightRows.map Grid.ofRows
private theorem box36653_12_gram97_right_eq : splitChild? row36653Orientation.signs box36653_12_gram97_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram97_right := by decide +kernel

private def box36653_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram97_left.bind (run row36653Orientation.signs 4 0x8210a28531808150))).map Grid.toRows)
private def box36653_12_gram98_run0 : Option (Grid 11) := box36653_12_gram98_run0Rows.map Grid.ofRows
private theorem box36653_12_gram98_run0_eq : (box36653_12_gram97_left.bind (run row36653Orientation.signs 4 0x8210a28531808150)) = box36653_12_gram98_run0 := by decide +kernel

private theorem box36653_12_gram98_run : box36653_12_gram97_left.bind (run row36653Orientation.signs 4 0x8210a28531808150) = box36653_12_gram98_run0 :=
  box36653_12_gram98_run0_eq

private def box36653_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram98_run0 0 0 0 5 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram98_left : Option (Grid 11) := box36653_12_gram98_leftRows.map Grid.ofRows
private theorem box36653_12_gram98_left_eq : splitChild? row36653Orientation.signs box36653_12_gram98_run0 0 0 0 5 (87961694398547) false = box36653_12_gram98_left := by decide +kernel

private def box36653_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram98_run0 0 0 0 5 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram98_right : Option (Grid 11) := box36653_12_gram98_rightRows.map Grid.ofRows
private theorem box36653_12_gram98_right_eq : splitChild? row36653Orientation.signs box36653_12_gram98_run0 0 0 0 5 (87961694398547) true = box36653_12_gram98_right := by decide +kernel

private def box36653_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram98_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310))).map Grid.toRows)
private def box36653_12_gram99_run0 : Option (Grid 11) := box36653_12_gram99_run0Rows.map Grid.ofRows
private theorem box36653_12_gram99_run0_eq : (box36653_12_gram98_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310)) = box36653_12_gram99_run0 := by decide +kernel

private theorem box36653_12_gram99_run : box36653_12_gram98_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310) = box36653_12_gram99_run0 :=
  box36653_12_gram99_run0_eq

def box36653_12_gram99 : Tree 11 := .close 6 0xa083a350a085a05253805310
private theorem box36653_12_gram99_checked : box36653_12_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram99_run (by decide +kernel)

private def box36653_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram98_right.bind (run row36653Orientation.signs 8 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210421064a8a68540856582405181502150))).map Grid.toRows)
private def box36653_12_gram100_run0 : Option (Grid 11) := box36653_12_gram100_run0Rows.map Grid.ofRows
private theorem box36653_12_gram100_run0_eq : (box36653_12_gram98_right.bind (run row36653Orientation.signs 8 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210421064a8a68540856582405181502150)) = box36653_12_gram100_run0 := by decide +kernel

private def box36653_12_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram100_run0.bind (run row36653Orientation.signs 8 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210))).map Grid.toRows)
private def box36653_12_gram100_run8 : Option (Grid 11) := box36653_12_gram100_run8Rows.map Grid.ofRows
private theorem box36653_12_gram100_run8_eq : (box36653_12_gram100_run0.bind (run row36653Orientation.signs 8 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210)) = box36653_12_gram100_run8 := by decide +kernel

private def box36653_12_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram100_run8.bind (run row36653Orientation.signs 6 0x83a0a380a360a085a083a682))).map Grid.toRows)
private def box36653_12_gram100_run16 : Option (Grid 11) := box36653_12_gram100_run16Rows.map Grid.ofRows
private theorem box36653_12_gram100_run16_eq : (box36653_12_gram100_run8.bind (run row36653Orientation.signs 6 0x83a0a380a360a085a083a682)) = box36653_12_gram100_run16 := by decide +kernel

private theorem box36653_12_gram100_run : box36653_12_gram98_right.bind (run row36653Orientation.signs 22 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210421064a8a68540856582405181502150) = box36653_12_gram100_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210421064a8a68540856582405181502150 box36653_12_gram100_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210 box36653_12_gram100_run8_eq (box36653_12_gram100_run16_eq))

def box36653_12_gram100 : Tree 11 := .close 22 0x83a0a380a360a085a083a682a0526052a3424286a285658243808210421064a8a68540856582405181502150
private theorem box36653_12_gram100_checked : box36653_12_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram100_run (by decide +kernel)

def box36653_12_gram98 : Tree 11 := .split 4 0x8210a28531808150 0 5 (87961694398547) box36653_12_gram99 box36653_12_gram100
private theorem box36653_12_gram98_checked : box36653_12_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram98_run box36653_12_gram98_left_eq box36653_12_gram98_right_eq box36653_12_gram99_checked box36653_12_gram100_checked

private def box36653_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram97_right.bind (run row36653Orientation.signs 8 0xa083a350a0855083a05253a8a2855380))).map Grid.toRows)
private def box36653_12_gram101_run0 : Option (Grid 11) := box36653_12_gram101_run0Rows.map Grid.ofRows
private theorem box36653_12_gram101_run0_eq : (box36653_12_gram97_right.bind (run row36653Orientation.signs 8 0xa083a350a0855083a05253a8a2855380)) = box36653_12_gram101_run0 := by decide +kernel

private theorem box36653_12_gram101_run : box36653_12_gram97_right.bind (run row36653Orientation.signs 8 0xa083a350a0855083a05253a8a2855380) = box36653_12_gram101_run0 :=
  box36653_12_gram101_run0_eq

def box36653_12_gram101 : Tree 11 := .close 8 0xa083a350a0855083a05253a8a2855380
private theorem box36653_12_gram101_checked : box36653_12_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram101_run (by decide +kernel)

def box36653_12_gram97 : Tree 11 := .split 4 0x5310821031808150 5 8 (-125243122861796) box36653_12_gram98 box36653_12_gram101
private theorem box36653_12_gram97_checked : box36653_12_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram97_run box36653_12_gram97_left_eq box36653_12_gram97_right_eq box36653_12_gram98_checked box36653_12_gram101_checked

def box36653_12_gram93 : Tree 11 := .split 1 0x2150 0 8 (125243122861795) box36653_12_gram94 box36653_12_gram97
private theorem box36653_12_gram93_checked : box36653_12_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram93_run box36653_12_gram93_left_eq box36653_12_gram93_right_eq box36653_12_gram94_checked box36653_12_gram97_checked

def box36653_12_gram87 : Tree 11 := .split 1 0x53a8 0 5 (75534551577465) box36653_12_gram88 box36653_12_gram93
private theorem box36653_12_gram87_checked : box36653_12_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram87_run box36653_12_gram87_left_eq box36653_12_gram87_right_eq box36653_12_gram88_checked box36653_12_gram93_checked

def box36653_12_gram73 : Tree 11 := .split 0 0x0 5 8 (-150097408503961) box36653_12_gram74 box36653_12_gram87
private theorem box36653_12_gram73_checked : box36653_12_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram73_run box36653_12_gram73_left_eq box36653_12_gram73_right_eq box36653_12_gram74_checked box36653_12_gram87_checked

def box36653_12_gram67 : Tree 11 := .split 1 0xa083 0 5 (50680265935300) box36653_12_gram68 box36653_12_gram73
private theorem box36653_12_gram67_checked : box36653_12_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram67_run box36653_12_gram67_left_eq box36653_12_gram67_right_eq box36653_12_gram68_checked box36653_12_gram73_checked

private def box36653_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram66_right.bind (run row36653Orientation.signs 2 0x60838130))).map Grid.toRows)
private def box36653_12_gram102_run0 : Option (Grid 11) := box36653_12_gram102_run0Rows.map Grid.ofRows
private theorem box36653_12_gram102_run0_eq : (box36653_12_gram66_right.bind (run row36653Orientation.signs 2 0x60838130)) = box36653_12_gram102_run0 := by decide +kernel

private theorem box36653_12_gram102_run : box36653_12_gram66_right.bind (run row36653Orientation.signs 2 0x60838130) = box36653_12_gram102_run0 :=
  box36653_12_gram102_run0_eq

private def box36653_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram102_run0 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram102_left : Option (Grid 11) := box36653_12_gram102_leftRows.map Grid.ofRows
private theorem box36653_12_gram102_left_eq : splitChild? row36653Orientation.signs box36653_12_gram102_run0 0 0 0 5 (50680265935300) false = box36653_12_gram102_left := by decide +kernel

private def box36653_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram102_run0 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram102_right : Option (Grid 11) := box36653_12_gram102_rightRows.map Grid.ofRows
private theorem box36653_12_gram102_right_eq : splitChild? row36653Orientation.signs box36653_12_gram102_run0 0 0 0 5 (50680265935300) true = box36653_12_gram102_right := by decide +kernel

private def box36653_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram102_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520))).map Grid.toRows)
private def box36653_12_gram103_run0 : Option (Grid 11) := box36653_12_gram103_run0Rows.map Grid.ofRows
private theorem box36653_12_gram103_run0_eq : (box36653_12_gram102_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520)) = box36653_12_gram103_run0 := by decide +kernel

private theorem box36653_12_gram103_run : box36653_12_gram102_left.bind (run row36653Orientation.signs 7 0x5321502131603120615221506520) = box36653_12_gram103_run0 :=
  box36653_12_gram103_run0_eq

private def box36653_12_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram103_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram103_left : Option (Grid 11) := box36653_12_gram103_leftRows.map Grid.ofRows
private theorem box36653_12_gram103_left_eq : splitChild? row36653Orientation.signs box36653_12_gram103_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram103_left := by decide +kernel

private def box36653_12_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram103_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram103_right : Option (Grid 11) := box36653_12_gram103_rightRows.map Grid.ofRows
private theorem box36653_12_gram103_right_eq : splitChild? row36653Orientation.signs box36653_12_gram103_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram103_right := by decide +kernel

private def box36653_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram103_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210a254425140514210321054a8a285408521508210))).map Grid.toRows)
private def box36653_12_gram104_run0 : Option (Grid 11) := box36653_12_gram104_run0Rows.map Grid.ofRows
private theorem box36653_12_gram104_run0_eq : (box36653_12_gram103_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210a254425140514210321054a8a285408521508210)) = box36653_12_gram104_run0 := by decide +kernel

private def box36653_12_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram104_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210a2544251))).map Grid.toRows)
private def box36653_12_gram104_run8 : Option (Grid 11) := box36653_12_gram104_run8Rows.map Grid.ofRows
private theorem box36653_12_gram104_run8_eq : (box36653_12_gram104_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210a2544251)) = box36653_12_gram104_run8 := by decide +kernel

private def box36653_12_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram104_run8.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_12_gram104_run16 : Option (Grid 11) := box36653_12_gram104_run16Rows.map Grid.ofRows
private theorem box36653_12_gram104_run16_eq : (box36653_12_gram104_run8.bind (run row36653Orientation.signs 1 0x6350)) = box36653_12_gram104_run16 := by decide +kernel

private theorem box36653_12_gram104_run : box36653_12_gram103_left.bind (run row36653Orientation.signs 17 0x6350653053a8a342438053604210a254425140514210321054a8a285408521508210) = box36653_12_gram104_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6350653053a8a342438053604210a254425140514210321054a8a285408521508210 box36653_12_gram104_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6350653053a8a342438053604210a2544251 box36653_12_gram104_run8_eq (box36653_12_gram104_run16_eq))

def box36653_12_gram104 : Tree 11 := .close 17 0x6350653053a8a342438053604210a254425140514210321054a8a285408521508210
private theorem box36653_12_gram104_checked : box36653_12_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram103_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram104_run (by decide +kernel)

private def box36653_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram103_right.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15261526052653053a8a2858250))).map Grid.toRows)
private def box36653_12_gram105_run0 : Option (Grid 11) := box36653_12_gram105_run0Rows.map Grid.ofRows
private theorem box36653_12_gram105_run0_eq : (box36653_12_gram103_right.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15261526052653053a8a2858250)) = box36653_12_gram105_run0 := by decide +kernel

private def box36653_12_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram105_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160))).map Grid.toRows)
private def box36653_12_gram105_run8 : Option (Grid 11) := box36653_12_gram105_run8Rows.map Grid.ofRows
private theorem box36653_12_gram105_run8_eq : (box36653_12_gram105_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160)) = box36653_12_gram105_run8 := by decide +kernel

private theorem box36653_12_gram105_run : box36653_12_gram103_right.bind (run row36653Orientation.signs 12 0x53a8a36153603160a685a15261526052653053a8a2858250) = box36653_12_gram105_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a36153603160a685a15261526052653053a8a2858250 box36653_12_gram105_run0_eq (box36653_12_gram105_run8_eq)

def box36653_12_gram105 : Tree 11 := .close 12 0x53a8a36153603160a685a15261526052653053a8a2858250
private theorem box36653_12_gram105_checked : box36653_12_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram103_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram105_run (by decide +kernel)

def box36653_12_gram103 : Tree 11 := .split 7 0x5321502131603120615221506520 5 8 (-150097408503961) box36653_12_gram104 box36653_12_gram105
private theorem box36653_12_gram103_checked : box36653_12_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram102_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram103_run box36653_12_gram103_left_eq box36653_12_gram103_right_eq box36653_12_gram104_checked box36653_12_gram105_checked

private def box36653_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram102_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram106_run0 : Option (Grid 11) := box36653_12_gram106_run0Rows.map Grid.ofRows
private theorem box36653_12_gram106_run0_eq : (box36653_12_gram102_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram106_run0 := by decide +kernel

private theorem box36653_12_gram106_run : box36653_12_gram102_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram106_run0 :=
  box36653_12_gram106_run0_eq

private def box36653_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram106_run0 0 0 5 8 (-150097408503961) false).map Grid.toRows)
private def box36653_12_gram106_left : Option (Grid 11) := box36653_12_gram106_leftRows.map Grid.ofRows
private theorem box36653_12_gram106_left_eq : splitChild? row36653Orientation.signs box36653_12_gram106_run0 0 0 5 8 (-150097408503961) false = box36653_12_gram106_left := by decide +kernel

private def box36653_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram106_run0 0 0 5 8 (-150097408503961) true).map Grid.toRows)
private def box36653_12_gram106_right : Option (Grid 11) := box36653_12_gram106_rightRows.map Grid.ofRows
private theorem box36653_12_gram106_right_eq : splitChild? row36653Orientation.signs box36653_12_gram106_run0 0 0 5 8 (-150097408503961) true = box36653_12_gram106_right := by decide +kernel

private def box36653_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram106_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580))).map Grid.toRows)
private def box36653_12_gram107_run0 : Option (Grid 11) := box36653_12_gram107_run0Rows.map Grid.ofRows
private theorem box36653_12_gram107_run0_eq : (box36653_12_gram106_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580)) = box36653_12_gram107_run0 := by decide +kernel

private theorem box36653_12_gram107_run : box36653_12_gram106_left.bind (run row36653Orientation.signs 6 0x421054a882a5408561526580) = box36653_12_gram107_run0 :=
  box36653_12_gram107_run0_eq

private def box36653_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram107_run0 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram107_left : Option (Grid 11) := box36653_12_gram107_leftRows.map Grid.ofRows
private theorem box36653_12_gram107_left_eq : splitChild? row36653Orientation.signs box36653_12_gram107_run0 0 0 0 8 (174951694146125) false = box36653_12_gram107_left := by decide +kernel

private def box36653_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram107_run0 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram107_right : Option (Grid 11) := box36653_12_gram107_rightRows.map Grid.ofRows
private theorem box36653_12_gram107_right_eq : splitChild? row36653Orientation.signs box36653_12_gram107_run0 0 0 0 8 (174951694146125) true = box36653_12_gram107_right := by decide +kernel

private def box36653_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram107_left.bind (run row36653Orientation.signs 8 0xa083a3424286a05264315310a285618464314380318081508210))).map Grid.toRows)
private def box36653_12_gram108_run0 : Option (Grid 11) := box36653_12_gram108_run0Rows.map Grid.ofRows
private theorem box36653_12_gram108_run0_eq : (box36653_12_gram107_left.bind (run row36653Orientation.signs 8 0xa083a3424286a05264315310a285618464314380318081508210)) = box36653_12_gram108_run0 := by decide +kernel

private def box36653_12_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram108_run0.bind (run row36653Orientation.signs 5 0xa083a3424286a0526431))).map Grid.toRows)
private def box36653_12_gram108_run8 : Option (Grid 11) := box36653_12_gram108_run8Rows.map Grid.ofRows
private theorem box36653_12_gram108_run8_eq : (box36653_12_gram108_run0.bind (run row36653Orientation.signs 5 0xa083a3424286a0526431)) = box36653_12_gram108_run8 := by decide +kernel

private theorem box36653_12_gram108_run : box36653_12_gram107_left.bind (run row36653Orientation.signs 13 0xa083a3424286a05264315310a285618464314380318081508210) = box36653_12_gram108_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a3424286a05264315310a285618464314380318081508210 box36653_12_gram108_run0_eq (box36653_12_gram108_run8_eq)

private def box36653_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram108_run8 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram108_left : Option (Grid 11) := box36653_12_gram108_leftRows.map Grid.ofRows
private theorem box36653_12_gram108_left_eq : splitChild? row36653Orientation.signs box36653_12_gram108_run8 0 0 0 5 (75534551577465) false = box36653_12_gram108_left := by decide +kernel

private def box36653_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram108_run8 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram108_right : Option (Grid 11) := box36653_12_gram108_rightRows.map Grid.ofRows
private theorem box36653_12_gram108_right_eq : splitChild? row36653Orientation.signs box36653_12_gram108_run8 0 0 0 5 (75534551577465) true = box36653_12_gram108_right := by decide +kernel

private def box36653_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram108_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5a0522150))).map Grid.toRows)
private def box36653_12_gram109_run0 : Option (Grid 11) := box36653_12_gram109_run0Rows.map Grid.ofRows
private theorem box36653_12_gram109_run0_eq : (box36653_12_gram108_left.bind (run row36653Orientation.signs 8 0x6350653053a8a342438053604210321040a5a0522150)) = box36653_12_gram109_run0 := by decide +kernel

private def box36653_12_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram109_run0.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_12_gram109_run8 : Option (Grid 11) := box36653_12_gram109_run8Rows.map Grid.ofRows
private theorem box36653_12_gram109_run8_eq : (box36653_12_gram109_run0.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_12_gram109_run8 := by decide +kernel

private theorem box36653_12_gram109_run : box36653_12_gram108_left.bind (run row36653Orientation.signs 11 0x6350653053a8a342438053604210321040a5a0522150) = box36653_12_gram109_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6350653053a8a342438053604210321040a5a0522150 box36653_12_gram109_run0_eq (box36653_12_gram109_run8_eq)

def box36653_12_gram109 : Tree 11 := .close 11 0x6350653053a8a342438053604210321040a5a0522150
private theorem box36653_12_gram109_checked : box36653_12_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram108_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram109_run (by decide +kernel)

private def box36653_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram108_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a685a05460526580))).map Grid.toRows)
private def box36653_12_gram110_run0 : Option (Grid 11) := box36653_12_gram110_run0Rows.map Grid.ofRows
private theorem box36653_12_gram110_run0_eq : (box36653_12_gram108_right.bind (run row36653Orientation.signs 8 0xa450541040a5a083a360a685a05460526580)) = box36653_12_gram110_run0 := by decide +kernel

private def box36653_12_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram110_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_12_gram110_run8 : Option (Grid 11) := box36653_12_gram110_run8Rows.map Grid.ofRows
private theorem box36653_12_gram110_run8_eq : (box36653_12_gram110_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_12_gram110_run8 := by decide +kernel

private theorem box36653_12_gram110_run : box36653_12_gram108_right.bind (run row36653Orientation.signs 9 0xa450541040a5a083a360a685a05460526580) = box36653_12_gram110_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa450541040a5a083a360a685a05460526580 box36653_12_gram110_run0_eq (box36653_12_gram110_run8_eq)

def box36653_12_gram110 : Tree 11 := .close 9 0xa450541040a5a083a360a685a05460526580
private theorem box36653_12_gram110_checked : box36653_12_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram110_run (by decide +kernel)

def box36653_12_gram108 : Tree 11 := .split 13 0xa083a3424286a05264315310a285618464314380318081508210 0 5 (75534551577465) box36653_12_gram109 box36653_12_gram110
private theorem box36653_12_gram108_checked : box36653_12_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram107_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram108_run box36653_12_gram108_left_eq box36653_12_gram108_right_eq box36653_12_gram109_checked box36653_12_gram110_checked

private def box36653_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram107_right.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160a086a685a18561526052658081508130))).map Grid.toRows)
private def box36653_12_gram111_run0 : Option (Grid 11) := box36653_12_gram111_run0Rows.map Grid.ofRows
private theorem box36653_12_gram111_run0_eq : (box36653_12_gram107_right.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160a086a685a18561526052658081508130)) = box36653_12_gram111_run0 := by decide +kernel

private def box36653_12_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram111_run0.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160))).map Grid.toRows)
private def box36653_12_gram111_run8 : Option (Grid 11) := box36653_12_gram111_run8Rows.map Grid.ofRows
private theorem box36653_12_gram111_run8_eq : (box36653_12_gram111_run0.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160)) = box36653_12_gram111_run8 := by decide +kernel

private def box36653_12_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram111_run8.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a8))).map Grid.toRows)
private def box36653_12_gram111_run16 : Option (Grid 11) := box36653_12_gram111_run16Rows.map Grid.ofRows
private theorem box36653_12_gram111_run16_eq : (box36653_12_gram111_run8.bind (run row36653Orientation.signs 8 0xa1535381a360a1603160a650635053a8)) = box36653_12_gram111_run16 := by decide +kernel

private theorem box36653_12_gram111_run : box36653_12_gram107_right.bind (run row36653Orientation.signs 24 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160a086a685a18561526052658081508130) = box36653_12_gram111_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160a086a685a18561526052658081508130 box36653_12_gram111_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160 box36653_12_gram111_run8_eq (box36653_12_gram111_run16_eq))

def box36653_12_gram111 : Tree 11 := .close 24 0xa1535381a360a1603160a650635053a860a86184a083a3616431438053603160a086a685a18561526052658081508130
private theorem box36653_12_gram111_checked : box36653_12_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram107_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram111_run (by decide +kernel)

def box36653_12_gram107 : Tree 11 := .split 6 0x421054a882a5408561526580 0 8 (174951694146125) box36653_12_gram108 box36653_12_gram111
private theorem box36653_12_gram107_checked : box36653_12_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram107_run box36653_12_gram107_left_eq box36653_12_gram107_right_eq box36653_12_gram108_checked box36653_12_gram111_checked

private theorem box36653_12_gram112_run : box36653_12_gram106_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram106_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram106_right

private def box36653_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram106_right 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram112_left : Option (Grid 11) := box36653_12_gram112_leftRows.map Grid.ofRows
private theorem box36653_12_gram112_left_eq : splitChild? row36653Orientation.signs box36653_12_gram106_right 0 0 0 8 (174951694146125) false = box36653_12_gram112_left := by decide +kernel

private def box36653_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram106_right 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram112_right : Option (Grid 11) := box36653_12_gram112_rightRows.map Grid.ofRows
private theorem box36653_12_gram112_right_eq : splitChild? row36653Orientation.signs box36653_12_gram106_right 0 0 0 8 (174951694146125) true = box36653_12_gram112_right := by decide +kernel

private def box36653_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram112_left.bind (run row36653Orientation.signs 6 0x408343804083531031808150))).map Grid.toRows)
private def box36653_12_gram113_run0 : Option (Grid 11) := box36653_12_gram113_run0Rows.map Grid.ofRows
private theorem box36653_12_gram113_run0_eq : (box36653_12_gram112_left.bind (run row36653Orientation.signs 6 0x408343804083531031808150)) = box36653_12_gram113_run0 := by decide +kernel

private theorem box36653_12_gram113_run : box36653_12_gram112_left.bind (run row36653Orientation.signs 6 0x408343804083531031808150) = box36653_12_gram113_run0 :=
  box36653_12_gram113_run0_eq

private def box36653_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram113_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram113_left : Option (Grid 11) := box36653_12_gram113_leftRows.map Grid.ofRows
private theorem box36653_12_gram113_left_eq : splitChild? row36653Orientation.signs box36653_12_gram113_run0 0 0 0 5 (75534551577465) false = box36653_12_gram113_left := by decide +kernel

private def box36653_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram113_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram113_right : Option (Grid 11) := box36653_12_gram113_rightRows.map Grid.ofRows
private theorem box36653_12_gram113_right_eq : splitChild? row36653Orientation.signs box36653_12_gram113_run0 0 0 0 5 (75534551577465) true = box36653_12_gram113_right := by decide +kernel

private def box36653_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram113_left.bind (run row36653Orientation.signs 4 0x4210536021505310))).map Grid.toRows)
private def box36653_12_gram114_run0 : Option (Grid 11) := box36653_12_gram114_run0Rows.map Grid.ofRows
private theorem box36653_12_gram114_run0_eq : (box36653_12_gram113_left.bind (run row36653Orientation.signs 4 0x4210536021505310)) = box36653_12_gram114_run0 := by decide +kernel

private theorem box36653_12_gram114_run : box36653_12_gram113_left.bind (run row36653Orientation.signs 4 0x4210536021505310) = box36653_12_gram114_run0 :=
  box36653_12_gram114_run0_eq

private def box36653_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram114_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram114_left : Option (Grid 11) := box36653_12_gram114_leftRows.map Grid.ofRows
private theorem box36653_12_gram114_left_eq : splitChild? row36653Orientation.signs box36653_12_gram114_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram114_left := by decide +kernel

private def box36653_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram114_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram114_right : Option (Grid 11) := box36653_12_gram114_rightRows.map Grid.ofRows
private theorem box36653_12_gram114_right_eq : splitChild? row36653Orientation.signs box36653_12_gram114_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram114_right := by decide +kernel

private def box36653_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram114_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a083a052a3423210a685a285318082508150))).map Grid.toRows)
private def box36653_12_gram115_run0 : Option (Grid 11) := box36653_12_gram115_run0Rows.map Grid.ofRows
private theorem box36653_12_gram115_run0_eq : (box36653_12_gram114_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a083a052a3423210a685a285318082508150)) = box36653_12_gram115_run0 := by decide +kernel

private def box36653_12_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram115_run0.bind (run row36653Orientation.signs 5 0x6350653053a860a8a083))).map Grid.toRows)
private def box36653_12_gram115_run8 : Option (Grid 11) := box36653_12_gram115_run8Rows.map Grid.ofRows
private theorem box36653_12_gram115_run8_eq : (box36653_12_gram115_run0.bind (run row36653Orientation.signs 5 0x6350653053a860a8a083)) = box36653_12_gram115_run8 := by decide +kernel

private theorem box36653_12_gram115_run : box36653_12_gram114_left.bind (run row36653Orientation.signs 13 0x6350653053a860a8a083a052a3423210a685a285318082508150) = box36653_12_gram115_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6350653053a860a8a083a052a3423210a685a285318082508150 box36653_12_gram115_run0_eq (box36653_12_gram115_run8_eq)

def box36653_12_gram115 : Tree 11 := .close 13 0x6350653053a860a8a083a052a3423210a685a285318082508150
private theorem box36653_12_gram115_checked : box36653_12_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram114_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram115_run (by decide +kernel)

private def box36653_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram114_right.bind (run row36653Orientation.signs 3 0x835053a85380))).map Grid.toRows)
private def box36653_12_gram116_run0 : Option (Grid 11) := box36653_12_gram116_run0Rows.map Grid.ofRows
private theorem box36653_12_gram116_run0_eq : (box36653_12_gram114_right.bind (run row36653Orientation.signs 3 0x835053a85380)) = box36653_12_gram116_run0 := by decide +kernel

private theorem box36653_12_gram116_run : box36653_12_gram114_right.bind (run row36653Orientation.signs 3 0x835053a85380) = box36653_12_gram116_run0 :=
  box36653_12_gram116_run0_eq

def box36653_12_gram116 : Tree 11 := .close 3 0x835053a85380
private theorem box36653_12_gram116_checked : box36653_12_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram114_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram116_run (by decide +kernel)

def box36653_12_gram114 : Tree 11 := .split 4 0x4210536021505310 5 8 (-125243122861796) box36653_12_gram115 box36653_12_gram116
private theorem box36653_12_gram114_checked : box36653_12_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram114_run box36653_12_gram114_left_eq box36653_12_gram114_right_eq box36653_12_gram115_checked box36653_12_gram116_checked

private def box36653_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram113_right.bind (run row36653Orientation.signs 4 0x5360821042102150))).map Grid.toRows)
private def box36653_12_gram117_run0 : Option (Grid 11) := box36653_12_gram117_run0Rows.map Grid.ofRows
private theorem box36653_12_gram117_run0_eq : (box36653_12_gram113_right.bind (run row36653Orientation.signs 4 0x5360821042102150)) = box36653_12_gram117_run0 := by decide +kernel

private theorem box36653_12_gram117_run : box36653_12_gram113_right.bind (run row36653Orientation.signs 4 0x5360821042102150) = box36653_12_gram117_run0 :=
  box36653_12_gram117_run0_eq

private def box36653_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram117_run0 0 0 5 8 (-125243122861796) false).map Grid.toRows)
private def box36653_12_gram117_left : Option (Grid 11) := box36653_12_gram117_leftRows.map Grid.ofRows
private theorem box36653_12_gram117_left_eq : splitChild? row36653Orientation.signs box36653_12_gram117_run0 0 0 5 8 (-125243122861796) false = box36653_12_gram117_left := by decide +kernel

private def box36653_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram117_run0 0 0 5 8 (-125243122861796) true).map Grid.toRows)
private def box36653_12_gram117_right : Option (Grid 11) := box36653_12_gram117_rightRows.map Grid.ofRows
private theorem box36653_12_gram117_right_eq : splitChild? row36653Orientation.signs box36653_12_gram117_run0 0 0 5 8 (-125243122861796) true = box36653_12_gram117_right := by decide +kernel

private def box36653_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram117_left.bind (run row36653Orientation.signs 8 0x53a86052a342438032604210a2854085658260526580))).map Grid.toRows)
private def box36653_12_gram118_run0 : Option (Grid 11) := box36653_12_gram118_run0Rows.map Grid.ofRows
private theorem box36653_12_gram118_run0_eq : (box36653_12_gram117_left.bind (run row36653Orientation.signs 8 0x53a86052a342438032604210a2854085658260526580)) = box36653_12_gram118_run0 := by decide +kernel

private def box36653_12_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram118_run0.bind (run row36653Orientation.signs 3 0x53a86052a342))).map Grid.toRows)
private def box36653_12_gram118_run8 : Option (Grid 11) := box36653_12_gram118_run8Rows.map Grid.ofRows
private theorem box36653_12_gram118_run8_eq : (box36653_12_gram118_run0.bind (run row36653Orientation.signs 3 0x53a86052a342)) = box36653_12_gram118_run8 := by decide +kernel

private theorem box36653_12_gram118_run : box36653_12_gram117_left.bind (run row36653Orientation.signs 11 0x53a86052a342438032604210a2854085658260526580) = box36653_12_gram118_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a86052a342438032604210a2854085658260526580 box36653_12_gram118_run0_eq (box36653_12_gram118_run8_eq)

private def box36653_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram118_run8 0 0 0 5 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram118_left : Option (Grid 11) := box36653_12_gram118_leftRows.map Grid.ofRows
private theorem box36653_12_gram118_left_eq : splitChild? row36653Orientation.signs box36653_12_gram118_run8 0 0 0 5 (87961694398547) false = box36653_12_gram118_left := by decide +kernel

private def box36653_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram118_run8 0 0 0 5 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram118_right : Option (Grid 11) := box36653_12_gram118_rightRows.map Grid.ofRows
private theorem box36653_12_gram118_right_eq : splitChild? row36653Orientation.signs box36653_12_gram118_run8 0 0 0 5 (87961694398547) true = box36653_12_gram118_right := by decide +kernel

private def box36653_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram118_left.bind (run row36653Orientation.signs 8 0xa853a3605360a6506350653053a8a685a083a0526052a342423131805360815021506530))).map Grid.toRows)
private def box36653_12_gram119_run0 : Option (Grid 11) := box36653_12_gram119_run0Rows.map Grid.ofRows
private theorem box36653_12_gram119_run0_eq : (box36653_12_gram118_left.bind (run row36653Orientation.signs 8 0xa853a3605360a6506350653053a8a685a083a0526052a342423131805360815021506530)) = box36653_12_gram119_run0 := by decide +kernel

private def box36653_12_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram119_run0.bind (run row36653Orientation.signs 8 0xa853a3605360a6506350653053a8a685a083a052))).map Grid.toRows)
private def box36653_12_gram119_run8 : Option (Grid 11) := box36653_12_gram119_run8Rows.map Grid.ofRows
private theorem box36653_12_gram119_run8_eq : (box36653_12_gram119_run0.bind (run row36653Orientation.signs 8 0xa853a3605360a6506350653053a8a685a083a052)) = box36653_12_gram119_run8 := by decide +kernel

private def box36653_12_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram119_run8.bind (run row36653Orientation.signs 2 0xa853a360))).map Grid.toRows)
private def box36653_12_gram119_run16 : Option (Grid 11) := box36653_12_gram119_run16Rows.map Grid.ofRows
private theorem box36653_12_gram119_run16_eq : (box36653_12_gram119_run8.bind (run row36653Orientation.signs 2 0xa853a360)) = box36653_12_gram119_run16 := by decide +kernel

private theorem box36653_12_gram119_run : box36653_12_gram118_left.bind (run row36653Orientation.signs 18 0xa853a3605360a6506350653053a8a685a083a0526052a342423131805360815021506530) = box36653_12_gram119_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa853a3605360a6506350653053a8a685a083a0526052a342423131805360815021506530 box36653_12_gram119_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa853a3605360a6506350653053a8a685a083a052 box36653_12_gram119_run8_eq (box36653_12_gram119_run16_eq))

def box36653_12_gram119 : Tree 11 := .close 18 0xa853a3605360a6506350653053a8a685a083a0526052a342423131805360815021506530
private theorem box36653_12_gram119_checked : box36653_12_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram119_run (by decide +kernel)

private def box36653_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram118_right.bind (run row36653Orientation.signs 8 0x325053a832a8a342438053608210421040852150))).map Grid.toRows)
private def box36653_12_gram120_run0 : Option (Grid 11) := box36653_12_gram120_run0Rows.map Grid.ofRows
private theorem box36653_12_gram120_run0_eq : (box36653_12_gram118_right.bind (run row36653Orientation.signs 8 0x325053a832a8a342438053608210421040852150)) = box36653_12_gram120_run0 := by decide +kernel

private def box36653_12_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram120_run0.bind (run row36653Orientation.signs 2 0x325053a8))).map Grid.toRows)
private def box36653_12_gram120_run8 : Option (Grid 11) := box36653_12_gram120_run8Rows.map Grid.ofRows
private theorem box36653_12_gram120_run8_eq : (box36653_12_gram120_run0.bind (run row36653Orientation.signs 2 0x325053a8)) = box36653_12_gram120_run8 := by decide +kernel

private theorem box36653_12_gram120_run : box36653_12_gram118_right.bind (run row36653Orientation.signs 10 0x325053a832a8a342438053608210421040852150) = box36653_12_gram120_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x325053a832a8a342438053608210421040852150 box36653_12_gram120_run0_eq (box36653_12_gram120_run8_eq)

def box36653_12_gram120 : Tree 11 := .close 10 0x325053a832a8a342438053608210421040852150
private theorem box36653_12_gram120_checked : box36653_12_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram120_run (by decide +kernel)

def box36653_12_gram118 : Tree 11 := .split 11 0x53a86052a342438032604210a2854085658260526580 0 5 (87961694398547) box36653_12_gram119 box36653_12_gram120
private theorem box36653_12_gram118_checked : box36653_12_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram118_run box36653_12_gram118_left_eq box36653_12_gram118_right_eq box36653_12_gram119_checked box36653_12_gram120_checked

private def box36653_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram117_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_12_gram121_run0 : Option (Grid 11) := box36653_12_gram121_run0Rows.map Grid.ofRows
private theorem box36653_12_gram121_run0_eq : (box36653_12_gram117_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_12_gram121_run0 := by decide +kernel

private theorem box36653_12_gram121_run : box36653_12_gram117_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_12_gram121_run0 :=
  box36653_12_gram121_run0_eq

private def box36653_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram121_run0 0 0 0 5 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram121_left : Option (Grid 11) := box36653_12_gram121_leftRows.map Grid.ofRows
private theorem box36653_12_gram121_left_eq : splitChild? row36653Orientation.signs box36653_12_gram121_run0 0 0 0 5 (87961694398547) false = box36653_12_gram121_left := by decide +kernel

private def box36653_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram121_run0 0 0 0 5 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram121_right : Option (Grid 11) := box36653_12_gram121_rightRows.map Grid.ofRows
private theorem box36653_12_gram121_right_eq : splitChild? row36653Orientation.signs box36653_12_gram121_run0 0 0 0 5 (87961694398547) true = box36653_12_gram121_right := by decide +kernel

private def box36653_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150))).map Grid.toRows)
private def box36653_12_gram122_run0 : Option (Grid 11) := box36653_12_gram122_run0Rows.map Grid.ofRows
private theorem box36653_12_gram122_run0_eq : (box36653_12_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150)) = box36653_12_gram122_run0 := by decide +kernel

private theorem box36653_12_gram122_run : box36653_12_gram121_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150) = box36653_12_gram122_run0 :=
  box36653_12_gram122_run0_eq

def box36653_12_gram122 : Tree 11 := .close 8 0x853053a8a34242315380318081502150
private theorem box36653_12_gram122_checked : box36653_12_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram122_run (by decide +kernel)

private def box36653_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram121_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150))).map Grid.toRows)
private def box36653_12_gram123_run0 : Option (Grid 11) := box36653_12_gram123_run0Rows.map Grid.ofRows
private theorem box36653_12_gram123_run0_eq : (box36653_12_gram121_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150)) = box36653_12_gram123_run0 := by decide +kernel

private theorem box36653_12_gram123_run : box36653_12_gram121_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150) = box36653_12_gram123_run0 :=
  box36653_12_gram123_run0_eq

def box36653_12_gram123 : Tree 11 := .close 8 0x835053a8a321a1855380318081502150
private theorem box36653_12_gram123_checked : box36653_12_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram123_run (by decide +kernel)

def box36653_12_gram121 : Tree 11 := .split 1 0xa285 0 5 (87961694398547) box36653_12_gram122 box36653_12_gram123
private theorem box36653_12_gram121_checked : box36653_12_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram121_run box36653_12_gram121_left_eq box36653_12_gram121_right_eq box36653_12_gram122_checked box36653_12_gram123_checked

def box36653_12_gram117 : Tree 11 := .split 4 0x5360821042102150 5 8 (-125243122861796) box36653_12_gram118 box36653_12_gram121
private theorem box36653_12_gram117_checked : box36653_12_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram117_run box36653_12_gram117_left_eq box36653_12_gram117_right_eq box36653_12_gram118_checked box36653_12_gram121_checked

def box36653_12_gram113 : Tree 11 := .split 6 0x408343804083531031808150 0 5 (75534551577465) box36653_12_gram114 box36653_12_gram117
private theorem box36653_12_gram113_checked : box36653_12_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram113_run box36653_12_gram113_left_eq box36653_12_gram113_right_eq box36653_12_gram114_checked box36653_12_gram117_checked

private def box36653_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram112_right.bind (run row36653Orientation.signs 8 0x53a8a34243803180536042104286a28540836582815243803260531082106083408331808130))).map Grid.toRows)
private def box36653_12_gram124_run0 : Option (Grid 11) := box36653_12_gram124_run0Rows.map Grid.ofRows
private theorem box36653_12_gram124_run0_eq : (box36653_12_gram112_right.bind (run row36653Orientation.signs 8 0x53a8a34243803180536042104286a28540836582815243803260531082106083408331808130)) = box36653_12_gram124_run0 := by decide +kernel

private def box36653_12_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram124_run0.bind (run row36653Orientation.signs 8 0x53a8a34243803180536042104286a285408365828152))).map Grid.toRows)
private def box36653_12_gram124_run8 : Option (Grid 11) := box36653_12_gram124_run8Rows.map Grid.ofRows
private theorem box36653_12_gram124_run8_eq : (box36653_12_gram124_run0.bind (run row36653Orientation.signs 8 0x53a8a34243803180536042104286a285408365828152)) = box36653_12_gram124_run8 := by decide +kernel

private def box36653_12_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram124_run8.bind (run row36653Orientation.signs 3 0x53a8a3424380))).map Grid.toRows)
private def box36653_12_gram124_run16 : Option (Grid 11) := box36653_12_gram124_run16Rows.map Grid.ofRows
private theorem box36653_12_gram124_run16_eq : (box36653_12_gram124_run8.bind (run row36653Orientation.signs 3 0x53a8a3424380)) = box36653_12_gram124_run16 := by decide +kernel

private theorem box36653_12_gram124_run : box36653_12_gram112_right.bind (run row36653Orientation.signs 19 0x53a8a34243803180536042104286a28540836582815243803260531082106083408331808130) = box36653_12_gram124_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x53a8a34243803180536042104286a28540836582815243803260531082106083408331808130 box36653_12_gram124_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x53a8a34243803180536042104286a285408365828152 box36653_12_gram124_run8_eq (box36653_12_gram124_run16_eq))

private def box36653_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram124_run16 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram124_left : Option (Grid 11) := box36653_12_gram124_leftRows.map Grid.ofRows
private theorem box36653_12_gram124_left_eq : splitChild? row36653Orientation.signs box36653_12_gram124_run16 0 0 0 5 (75534551577465) false = box36653_12_gram124_left := by decide +kernel

private def box36653_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram124_run16 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram124_right : Option (Grid 11) := box36653_12_gram124_rightRows.map Grid.ofRows
private theorem box36653_12_gram124_right_eq : splitChild? row36653Orientation.signs box36653_12_gram124_run16 0 0 0 5 (75534551577465) true = box36653_12_gram124_right := by decide +kernel

private def box36653_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram124_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431536063503150))).map Grid.toRows)
private def box36653_12_gram125_run0 : Option (Grid 11) := box36653_12_gram125_run0Rows.map Grid.ofRows
private theorem box36653_12_gram125_run0_eq : (box36653_12_gram124_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431536063503150)) = box36653_12_gram125_run0 := by decide +kernel

private theorem box36653_12_gram125_run : box36653_12_gram124_left.bind (run row36653Orientation.signs 7 0x83a5a385a3545431536063503150) = box36653_12_gram125_run0 :=
  box36653_12_gram125_run0_eq

def box36653_12_gram125 : Tree 11 := .close 7 0x83a5a385a3545431536063503150
private theorem box36653_12_gram125_checked : box36653_12_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram125_run (by decide +kernel)

private def box36653_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram124_right.bind (run row36653Orientation.signs 6 0x325053a832a8a35454313150))).map Grid.toRows)
private def box36653_12_gram126_run0 : Option (Grid 11) := box36653_12_gram126_run0Rows.map Grid.ofRows
private theorem box36653_12_gram126_run0_eq : (box36653_12_gram124_right.bind (run row36653Orientation.signs 6 0x325053a832a8a35454313150)) = box36653_12_gram126_run0 := by decide +kernel

private theorem box36653_12_gram126_run : box36653_12_gram124_right.bind (run row36653Orientation.signs 6 0x325053a832a8a35454313150) = box36653_12_gram126_run0 :=
  box36653_12_gram126_run0_eq

def box36653_12_gram126 : Tree 11 := .close 6 0x325053a832a8a35454313150
private theorem box36653_12_gram126_checked : box36653_12_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram126_run (by decide +kernel)

def box36653_12_gram124 : Tree 11 := .split 19 0x53a8a34243803180536042104286a28540836582815243803260531082106083408331808130 0 5 (75534551577465) box36653_12_gram125 box36653_12_gram126
private theorem box36653_12_gram124_checked : box36653_12_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram124_run box36653_12_gram124_left_eq box36653_12_gram124_right_eq box36653_12_gram125_checked box36653_12_gram126_checked

def box36653_12_gram112 : Tree 11 := .split 0 0x0 0 8 (174951694146125) box36653_12_gram113 box36653_12_gram124
private theorem box36653_12_gram112_checked : box36653_12_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram112_run box36653_12_gram112_left_eq box36653_12_gram112_right_eq box36653_12_gram113_checked box36653_12_gram124_checked

def box36653_12_gram106 : Tree 11 := .split 1 0x2150 5 8 (-150097408503961) box36653_12_gram107 box36653_12_gram112
private theorem box36653_12_gram106_checked : box36653_12_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram102_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram106_run box36653_12_gram106_left_eq box36653_12_gram106_right_eq box36653_12_gram107_checked box36653_12_gram112_checked

def box36653_12_gram102 : Tree 11 := .split 2 0x60838130 0 5 (50680265935300) box36653_12_gram103 box36653_12_gram106
private theorem box36653_12_gram102_checked : box36653_12_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram66_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram102_run box36653_12_gram102_left_eq box36653_12_gram102_right_eq box36653_12_gram103_checked box36653_12_gram106_checked

def box36653_12_gram66 : Tree 11 := .split 0 0x0 0 8 (150097408503960) box36653_12_gram67 box36653_12_gram102
private theorem box36653_12_gram66_checked : box36653_12_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram65_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram66_run box36653_12_gram66_left_eq box36653_12_gram66_right_eq box36653_12_gram67_checked box36653_12_gram102_checked

private theorem box36653_12_gram127_run : box36653_12_gram65_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram65_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram65_right

private def box36653_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram65_right 0 0 0 8 (150097408503960) false).map Grid.toRows)
private def box36653_12_gram127_left : Option (Grid 11) := box36653_12_gram127_leftRows.map Grid.ofRows
private theorem box36653_12_gram127_left_eq : splitChild? row36653Orientation.signs box36653_12_gram65_right 0 0 0 8 (150097408503960) false = box36653_12_gram127_left := by decide +kernel

private def box36653_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram65_right 0 0 0 8 (150097408503960) true).map Grid.toRows)
private def box36653_12_gram127_right : Option (Grid 11) := box36653_12_gram127_rightRows.map Grid.ofRows
private theorem box36653_12_gram127_right_eq : splitChild? row36653Orientation.signs box36653_12_gram65_right 0 0 0 8 (150097408503960) true = box36653_12_gram127_right := by decide +kernel

private theorem box36653_12_gram128_run : box36653_12_gram127_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram127_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram127_left

private def box36653_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram127_left 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram128_left : Option (Grid 11) := box36653_12_gram128_leftRows.map Grid.ofRows
private theorem box36653_12_gram128_left_eq : splitChild? row36653Orientation.signs box36653_12_gram127_left 0 0 5 8 (-50680265935301) false = box36653_12_gram128_left := by decide +kernel

private def box36653_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram127_left 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram128_right : Option (Grid 11) := box36653_12_gram128_rightRows.map Grid.ofRows
private theorem box36653_12_gram128_right_eq : splitChild? row36653Orientation.signs box36653_12_gram127_left 0 0 5 8 (-50680265935301) true = box36653_12_gram128_right := by decide +kernel

private def box36653_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram128_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram129_run0 : Option (Grid 11) := box36653_12_gram129_run0Rows.map Grid.ofRows
private theorem box36653_12_gram129_run0_eq : (box36653_12_gram128_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram129_run0 := by decide +kernel

private theorem box36653_12_gram129_run : box36653_12_gram128_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram129_run0 :=
  box36653_12_gram129_run0_eq

private def box36653_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram129_run0 0 0 0 5 (61457642164671) false).map Grid.toRows)
private def box36653_12_gram129_left : Option (Grid 11) := box36653_12_gram129_leftRows.map Grid.ofRows
private theorem box36653_12_gram129_left_eq : splitChild? row36653Orientation.signs box36653_12_gram129_run0 0 0 0 5 (61457642164671) false = box36653_12_gram129_left := by decide +kernel

private def box36653_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram129_run0 0 0 0 5 (61457642164671) true).map Grid.toRows)
private def box36653_12_gram129_right : Option (Grid 11) := box36653_12_gram129_rightRows.map Grid.ofRows
private theorem box36653_12_gram129_right_eq : splitChild? row36653Orientation.signs box36653_12_gram129_run0 0 0 0 5 (61457642164671) true = box36653_12_gram129_right := by decide +kernel

private def box36653_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320))).map Grid.toRows)
private def box36653_12_gram130_run0 : Option (Grid 11) := box36653_12_gram130_run0Rows.map Grid.ofRows
private theorem box36653_12_gram130_run0_eq : (box36653_12_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320)) = box36653_12_gram130_run0 := by decide +kernel

private theorem box36653_12_gram130_run : box36653_12_gram129_left.bind (run row36653Orientation.signs 4 0x8053538050835320) = box36653_12_gram130_run0 :=
  box36653_12_gram130_run0_eq

def box36653_12_gram130 : Tree 11 := .close 4 0x8053538050835320
private theorem box36653_12_gram130_checked : box36653_12_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram130_run (by decide +kernel)

private theorem box36653_12_gram131_run : box36653_12_gram129_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram129_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram129_right

private def box36653_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram129_right 0 0 0 8 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram131_left : Option (Grid 11) := box36653_12_gram131_leftRows.map Grid.ofRows
private theorem box36653_12_gram131_left_eq : splitChild? row36653Orientation.signs box36653_12_gram129_right 0 0 0 8 (125243122861795) false = box36653_12_gram131_left := by decide +kernel

private def box36653_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram129_right 0 0 0 8 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram131_right : Option (Grid 11) := box36653_12_gram131_rightRows.map Grid.ofRows
private theorem box36653_12_gram131_right_eq : splitChild? row36653Orientation.signs box36653_12_gram129_right 0 0 0 8 (125243122861795) true = box36653_12_gram131_right := by decide +kernel

private theorem box36653_12_gram132_run : box36653_12_gram131_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram131_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram131_left

private def box36653_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram131_left 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram132_left : Option (Grid 11) := box36653_12_gram132_leftRows.map Grid.ofRows
private theorem box36653_12_gram132_left_eq : splitChild? row36653Orientation.signs box36653_12_gram131_left 0 0 5 8 (-75534551577466) false = box36653_12_gram132_left := by decide +kernel

private def box36653_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram131_left 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram132_right : Option (Grid 11) := box36653_12_gram132_rightRows.map Grid.ofRows
private theorem box36653_12_gram132_right_eq : splitChild? row36653Orientation.signs box36653_12_gram131_left 0 0 5 8 (-75534551577466) true = box36653_12_gram132_right := by decide +kernel

private def box36653_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram132_left.bind (run row36653Orientation.signs 6 0x80535380531053a831808150))).map Grid.toRows)
private def box36653_12_gram133_run0 : Option (Grid 11) := box36653_12_gram133_run0Rows.map Grid.ofRows
private theorem box36653_12_gram133_run0_eq : (box36653_12_gram132_left.bind (run row36653Orientation.signs 6 0x80535380531053a831808150)) = box36653_12_gram133_run0 := by decide +kernel

private theorem box36653_12_gram133_run : box36653_12_gram132_left.bind (run row36653Orientation.signs 6 0x80535380531053a831808150) = box36653_12_gram133_run0 :=
  box36653_12_gram133_run0_eq

def box36653_12_gram133 : Tree 11 := .close 6 0x80535380531053a831808150
private theorem box36653_12_gram133_checked : box36653_12_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram133_run (by decide +kernel)

private def box36653_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_12_gram134_run0 : Option (Grid 11) := box36653_12_gram134_run0Rows.map Grid.ofRows
private theorem box36653_12_gram134_run0_eq : (box36653_12_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_12_gram134_run0 := by decide +kernel

private theorem box36653_12_gram134_run : box36653_12_gram132_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_12_gram134_run0 :=
  box36653_12_gram134_run0_eq

def box36653_12_gram134 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_12_gram134_checked : box36653_12_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram134_run (by decide +kernel)

def box36653_12_gram132 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram133 box36653_12_gram134
private theorem box36653_12_gram132_checked : box36653_12_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram132_run box36653_12_gram132_left_eq box36653_12_gram132_right_eq box36653_12_gram133_checked box36653_12_gram134_checked

private theorem box36653_12_gram135_run : box36653_12_gram131_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram131_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram131_right

private def box36653_12_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram131_right 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram135_left : Option (Grid 11) := box36653_12_gram135_leftRows.map Grid.ofRows
private theorem box36653_12_gram135_left_eq : splitChild? row36653Orientation.signs box36653_12_gram131_right 0 0 5 8 (-75534551577466) false = box36653_12_gram135_left := by decide +kernel

private def box36653_12_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram131_right 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram135_right : Option (Grid 11) := box36653_12_gram135_rightRows.map Grid.ofRows
private theorem box36653_12_gram135_right_eq : splitChild? row36653Orientation.signs box36653_12_gram131_right 0 0 5 8 (-75534551577466) true = box36653_12_gram135_right := by decide +kernel

private def box36653_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram135_left.bind (run row36653Orientation.signs 6 0x50835380531053a831808150))).map Grid.toRows)
private def box36653_12_gram136_run0 : Option (Grid 11) := box36653_12_gram136_run0Rows.map Grid.ofRows
private theorem box36653_12_gram136_run0_eq : (box36653_12_gram135_left.bind (run row36653Orientation.signs 6 0x50835380531053a831808150)) = box36653_12_gram136_run0 := by decide +kernel

private theorem box36653_12_gram136_run : box36653_12_gram135_left.bind (run row36653Orientation.signs 6 0x50835380531053a831808150) = box36653_12_gram136_run0 :=
  box36653_12_gram136_run0_eq

def box36653_12_gram136 : Tree 11 := .close 6 0x50835380531053a831808150
private theorem box36653_12_gram136_checked : box36653_12_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram135_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram136_run (by decide +kernel)

private def box36653_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram135_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_12_gram137_run0 : Option (Grid 11) := box36653_12_gram137_run0Rows.map Grid.ofRows
private theorem box36653_12_gram137_run0_eq : (box36653_12_gram135_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_12_gram137_run0 := by decide +kernel

private theorem box36653_12_gram137_run : box36653_12_gram135_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_12_gram137_run0 :=
  box36653_12_gram137_run0_eq

def box36653_12_gram137 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_12_gram137_checked : box36653_12_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram135_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram137_run (by decide +kernel)

def box36653_12_gram135 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram136 box36653_12_gram137
private theorem box36653_12_gram135_checked : box36653_12_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram135_run box36653_12_gram135_left_eq box36653_12_gram135_right_eq box36653_12_gram136_checked box36653_12_gram137_checked

def box36653_12_gram131 : Tree 11 := .split 0 0x0 0 8 (125243122861795) box36653_12_gram132 box36653_12_gram135
private theorem box36653_12_gram131_checked : box36653_12_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram131_run box36653_12_gram131_left_eq box36653_12_gram131_right_eq box36653_12_gram132_checked box36653_12_gram135_checked

def box36653_12_gram129 : Tree 11 := .split 1 0x53a8 0 5 (61457642164671) box36653_12_gram130 box36653_12_gram131
private theorem box36653_12_gram129_checked : box36653_12_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram129_run box36653_12_gram129_left_eq box36653_12_gram129_right_eq box36653_12_gram130_checked box36653_12_gram131_checked

private def box36653_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram128_right.bind (run row36653Orientation.signs 4 0x4051508353a8a285))).map Grid.toRows)
private def box36653_12_gram138_run0 : Option (Grid 11) := box36653_12_gram138_run0Rows.map Grid.ofRows
private theorem box36653_12_gram138_run0_eq : (box36653_12_gram128_right.bind (run row36653Orientation.signs 4 0x4051508353a8a285)) = box36653_12_gram138_run0 := by decide +kernel

private theorem box36653_12_gram138_run : box36653_12_gram128_right.bind (run row36653Orientation.signs 4 0x4051508353a8a285) = box36653_12_gram138_run0 :=
  box36653_12_gram138_run0_eq

private def box36653_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram138_run0 0 0 0 5 (68901182579238) false).map Grid.toRows)
private def box36653_12_gram138_left : Option (Grid 11) := box36653_12_gram138_leftRows.map Grid.ofRows
private theorem box36653_12_gram138_left_eq : splitChild? row36653Orientation.signs box36653_12_gram138_run0 0 0 0 5 (68901182579238) false = box36653_12_gram138_left := by decide +kernel

private def box36653_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram138_run0 0 0 0 5 (68901182579238) true).map Grid.toRows)
private def box36653_12_gram138_right : Option (Grid 11) := box36653_12_gram138_rightRows.map Grid.ofRows
private theorem box36653_12_gram138_right_eq : splitChild? row36653Orientation.signs box36653_12_gram138_run0 0 0 0 5 (68901182579238) true = box36653_12_gram138_right := by decide +kernel

private def box36653_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram138_left.bind (run row36653Orientation.signs 8 0x8540541040a54085a0838053a05254a1405154805380a3858053a1524051548053802150))).map Grid.toRows)
private def box36653_12_gram139_run0 : Option (Grid 11) := box36653_12_gram139_run0Rows.map Grid.ofRows
private theorem box36653_12_gram139_run0_eq : (box36653_12_gram138_left.bind (run row36653Orientation.signs 8 0x8540541040a54085a0838053a05254a1405154805380a3858053a1524051548053802150)) = box36653_12_gram139_run0 := by decide +kernel

private def box36653_12_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram139_run0.bind (run row36653Orientation.signs 8 0x8540541040a54085a0838053a05254a140515480))).map Grid.toRows)
private def box36653_12_gram139_run8 : Option (Grid 11) := box36653_12_gram139_run8Rows.map Grid.ofRows
private theorem box36653_12_gram139_run8_eq : (box36653_12_gram139_run0.bind (run row36653Orientation.signs 8 0x8540541040a54085a0838053a05254a140515480)) = box36653_12_gram139_run8 := by decide +kernel

private def box36653_12_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram139_run8.bind (run row36653Orientation.signs 2 0x85405410))).map Grid.toRows)
private def box36653_12_gram139_run16 : Option (Grid 11) := box36653_12_gram139_run16Rows.map Grid.ofRows
private theorem box36653_12_gram139_run16_eq : (box36653_12_gram139_run8.bind (run row36653Orientation.signs 2 0x85405410)) = box36653_12_gram139_run16 := by decide +kernel

private theorem box36653_12_gram139_run : box36653_12_gram138_left.bind (run row36653Orientation.signs 18 0x8540541040a54085a0838053a05254a1405154805380a3858053a1524051548053802150) = box36653_12_gram139_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8540541040a54085a0838053a05254a1405154805380a3858053a1524051548053802150 box36653_12_gram139_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8540541040a54085a0838053a05254a140515480 box36653_12_gram139_run8_eq (box36653_12_gram139_run16_eq))

def box36653_12_gram139 : Tree 11 := .close 18 0x8540541040a54085a0838053a05254a1405154805380a3858053a1524051548053802150
private theorem box36653_12_gram139_checked : box36653_12_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram138_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram139_run (by decide +kernel)

private def box36653_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram138_right.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0a08340515480a385a052405154805380))).map Grid.toRows)
private def box36653_12_gram140_run0 : Option (Grid 11) := box36653_12_gram140_run0Rows.map Grid.ofRows
private theorem box36653_12_gram140_run0_eq : (box36653_12_gram138_right.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0a08340515480a385a052405154805380)) = box36653_12_gram140_run0 := by decide +kernel

private def box36653_12_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram140_run0.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0))).map Grid.toRows)
private def box36653_12_gram140_run8 : Option (Grid 11) := box36653_12_gram140_run8Rows.map Grid.ofRows
private theorem box36653_12_gram140_run8_eq : (box36653_12_gram140_run0.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0)) = box36653_12_gram140_run8 := by decide +kernel

private def box36653_12_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram140_run8.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a0))).map Grid.toRows)
private def box36653_12_gram140_run16 : Option (Grid 11) := box36653_12_gram140_run16Rows.map Grid.ofRows
private theorem box36653_12_gram140_run16_eq : (box36653_12_gram140_run8.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a0)) = box36653_12_gram140_run16 := by decide +kernel

private def box36653_12_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram140_run16.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a0))).map Grid.toRows)
private def box36653_12_gram140_run24 : Option (Grid 11) := box36653_12_gram140_run24Rows.map Grid.ofRows
private theorem box36653_12_gram140_run24_eq : (box36653_12_gram140_run16.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a0)) = box36653_12_gram140_run24 := by decide +kernel

private def box36653_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram140_run24.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0))).map Grid.toRows)
private def box36653_12_gram140_run32 : Option (Grid 11) := box36653_12_gram140_run32Rows.map Grid.ofRows
private theorem box36653_12_gram140_run32_eq : (box36653_12_gram140_run24.bind (run row36653Orientation.signs 8 0xa540a43043a840a5a05454a1a45154a0)) = box36653_12_gram140_run32 := by decide +kernel

private theorem box36653_12_gram140_run : box36653_12_gram138_right.bind (run row36653Orientation.signs 40 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0a08340515480a385a052405154805380) = box36653_12_gram140_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0a08340515480a385a052405154805380 box36653_12_gram140_run0_eq (run_from_eq row36653Orientation.signs 8 24 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0 box36653_12_gram140_run8_eq (run_from_eq row36653Orientation.signs 8 16 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a0 box36653_12_gram140_run16_eq (run_from_eq row36653Orientation.signs 8 8 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a0 box36653_12_gram140_run24_eq (box36653_12_gram140_run32_eq))))

def box36653_12_gram140 : Tree 11 := .close 40 0xa540a43043a840a5a05454a1a45154a0a450a150a340a054a08354a1405154a04380a450a340a154a054a083405154a04380a340a054405154a04380405154a0a08340515480a385a052405154805380
private theorem box36653_12_gram140_checked : box36653_12_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram140_run (by decide +kernel)

def box36653_12_gram138 : Tree 11 := .split 4 0x4051508353a8a285 0 5 (68901182579238) box36653_12_gram139 box36653_12_gram140
private theorem box36653_12_gram138_checked : box36653_12_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram138_run box36653_12_gram138_left_eq box36653_12_gram138_right_eq box36653_12_gram139_checked box36653_12_gram140_checked

def box36653_12_gram128 : Tree 11 := .split 0 0x0 5 8 (-50680265935301) box36653_12_gram129 box36653_12_gram138
private theorem box36653_12_gram128_checked : box36653_12_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram128_run box36653_12_gram128_left_eq box36653_12_gram128_right_eq box36653_12_gram129_checked box36653_12_gram138_checked

private def box36653_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram127_right.bind (run row36653Orientation.signs 3 0x608340838130))).map Grid.toRows)
private def box36653_12_gram141_run0 : Option (Grid 11) := box36653_12_gram141_run0Rows.map Grid.ofRows
private theorem box36653_12_gram141_run0_eq : (box36653_12_gram127_right.bind (run row36653Orientation.signs 3 0x608340838130)) = box36653_12_gram141_run0 := by decide +kernel

private theorem box36653_12_gram141_run : box36653_12_gram127_right.bind (run row36653Orientation.signs 3 0x608340838130) = box36653_12_gram141_run0 :=
  box36653_12_gram141_run0_eq

private def box36653_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram141_run0 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram141_left : Option (Grid 11) := box36653_12_gram141_leftRows.map Grid.ofRows
private theorem box36653_12_gram141_left_eq : splitChild? row36653Orientation.signs box36653_12_gram141_run0 0 0 5 8 (-50680265935301) false = box36653_12_gram141_left := by decide +kernel

private def box36653_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram141_run0 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram141_right : Option (Grid 11) := box36653_12_gram141_rightRows.map Grid.ofRows
private theorem box36653_12_gram141_right_eq : splitChild? row36653Orientation.signs box36653_12_gram141_run0 0 0 5 8 (-50680265935301) true = box36653_12_gram141_right := by decide +kernel

private def box36653_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram141_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_12_gram142_run0 : Option (Grid 11) := box36653_12_gram142_run0Rows.map Grid.ofRows
private theorem box36653_12_gram142_run0_eq : (box36653_12_gram141_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_12_gram142_run0 := by decide +kernel

private theorem box36653_12_gram142_run : box36653_12_gram141_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_12_gram142_run0 :=
  box36653_12_gram142_run0_eq

private def box36653_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram142_run0 0 0 0 5 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram142_left : Option (Grid 11) := box36653_12_gram142_leftRows.map Grid.ofRows
private theorem box36653_12_gram142_left_eq : splitChild? row36653Orientation.signs box36653_12_gram142_run0 0 0 0 5 (50680265935300) false = box36653_12_gram142_left := by decide +kernel

private def box36653_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram142_run0 0 0 0 5 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram142_right : Option (Grid 11) := box36653_12_gram142_rightRows.map Grid.ofRows
private theorem box36653_12_gram142_right_eq : splitChild? row36653Orientation.signs box36653_12_gram142_run0 0 0 0 5 (50680265935300) true = box36653_12_gram142_right := by decide +kernel

private def box36653_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram142_left.bind (run row36653Orientation.signs 8 0x5083536053a86052502121508530653065205320))).map Grid.toRows)
private def box36653_12_gram143_run0 : Option (Grid 11) := box36653_12_gram143_run0Rows.map Grid.ofRows
private theorem box36653_12_gram143_run0_eq : (box36653_12_gram142_left.bind (run row36653Orientation.signs 8 0x5083536053a86052502121508530653065205320)) = box36653_12_gram143_run0 := by decide +kernel

private def box36653_12_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram143_run0.bind (run row36653Orientation.signs 2 0x50835360))).map Grid.toRows)
private def box36653_12_gram143_run8 : Option (Grid 11) := box36653_12_gram143_run8Rows.map Grid.ofRows
private theorem box36653_12_gram143_run8_eq : (box36653_12_gram143_run0.bind (run row36653Orientation.signs 2 0x50835360)) = box36653_12_gram143_run8 := by decide +kernel

private theorem box36653_12_gram143_run : box36653_12_gram142_left.bind (run row36653Orientation.signs 10 0x5083536053a86052502121508530653065205320) = box36653_12_gram143_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5083536053a86052502121508530653065205320 box36653_12_gram143_run0_eq (box36653_12_gram143_run8_eq)

def box36653_12_gram143 : Tree 11 := .close 10 0x5083536053a86052502121508530653065205320
private theorem box36653_12_gram143_checked : box36653_12_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram143_run (by decide +kernel)

private def box36653_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram142_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram144_run0 : Option (Grid 11) := box36653_12_gram144_run0Rows.map Grid.ofRows
private theorem box36653_12_gram144_run0_eq : (box36653_12_gram142_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram144_run0 := by decide +kernel

private theorem box36653_12_gram144_run : box36653_12_gram142_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram144_run0 :=
  box36653_12_gram144_run0_eq

private def box36653_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram144_run0 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram144_left : Option (Grid 11) := box36653_12_gram144_leftRows.map Grid.ofRows
private theorem box36653_12_gram144_left_eq : splitChild? row36653Orientation.signs box36653_12_gram144_run0 0 0 0 8 (174951694146125) false = box36653_12_gram144_left := by decide +kernel

private def box36653_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram144_run0 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram144_right : Option (Grid 11) := box36653_12_gram144_rightRows.map Grid.ofRows
private theorem box36653_12_gram144_right_eq : splitChild? row36653Orientation.signs box36653_12_gram144_run0 0 0 0 8 (174951694146125) true = box36653_12_gram144_right := by decide +kernel

private def box36653_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram144_left.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_12_gram145_run0 : Option (Grid 11) := box36653_12_gram145_run0Rows.map Grid.ofRows
private theorem box36653_12_gram145_run0_eq : (box36653_12_gram144_left.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_12_gram145_run0 := by decide +kernel

private theorem box36653_12_gram145_run : box36653_12_gram144_left.bind (run row36653Orientation.signs 2 0x53103180) = box36653_12_gram145_run0 :=
  box36653_12_gram145_run0_eq

private def box36653_12_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram145_run0 0 0 0 5 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram145_left : Option (Grid 11) := box36653_12_gram145_leftRows.map Grid.ofRows
private theorem box36653_12_gram145_left_eq : splitChild? row36653Orientation.signs box36653_12_gram145_run0 0 0 0 5 (75534551577465) false = box36653_12_gram145_left := by decide +kernel

private def box36653_12_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram145_run0 0 0 0 5 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram145_right : Option (Grid 11) := box36653_12_gram145_rightRows.map Grid.ofRows
private theorem box36653_12_gram145_right_eq : splitChild? row36653Orientation.signs box36653_12_gram145_run0 0 0 0 5 (75534551577465) true = box36653_12_gram145_right := by decide +kernel

private def box36653_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram145_left.bind (run row36653Orientation.signs 2 0x50835380))).map Grid.toRows)
private def box36653_12_gram146_run0 : Option (Grid 11) := box36653_12_gram146_run0Rows.map Grid.ofRows
private theorem box36653_12_gram146_run0_eq : (box36653_12_gram145_left.bind (run row36653Orientation.signs 2 0x50835380)) = box36653_12_gram146_run0 := by decide +kernel

private theorem box36653_12_gram146_run : box36653_12_gram145_left.bind (run row36653Orientation.signs 2 0x50835380) = box36653_12_gram146_run0 :=
  box36653_12_gram146_run0_eq

def box36653_12_gram146 : Tree 11 := .close 2 0x50835380
private theorem box36653_12_gram146_checked : box36653_12_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram145_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram146_run (by decide +kernel)

private theorem box36653_12_gram147_run : box36653_12_gram145_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram145_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram145_right

private def box36653_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram145_right 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram147_left : Option (Grid 11) := box36653_12_gram147_leftRows.map Grid.ofRows
private theorem box36653_12_gram147_left_eq : splitChild? row36653Orientation.signs box36653_12_gram145_right 0 0 5 8 (-75534551577466) false = box36653_12_gram147_left := by decide +kernel

private def box36653_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram145_right 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram147_right : Option (Grid 11) := box36653_12_gram147_rightRows.map Grid.ofRows
private theorem box36653_12_gram147_right_eq : splitChild? row36653Orientation.signs box36653_12_gram145_right 0 0 5 8 (-75534551577466) true = box36653_12_gram147_right := by decide +kernel

private def box36653_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram147_left.bind (run row36653Orientation.signs 6 0x835053a8a385508353a85380))).map Grid.toRows)
private def box36653_12_gram148_run0 : Option (Grid 11) := box36653_12_gram148_run0Rows.map Grid.ofRows
private theorem box36653_12_gram148_run0_eq : (box36653_12_gram147_left.bind (run row36653Orientation.signs 6 0x835053a8a385508353a85380)) = box36653_12_gram148_run0 := by decide +kernel

private theorem box36653_12_gram148_run : box36653_12_gram147_left.bind (run row36653Orientation.signs 6 0x835053a8a385508353a85380) = box36653_12_gram148_run0 :=
  box36653_12_gram148_run0_eq

def box36653_12_gram148 : Tree 11 := .close 6 0x835053a8a385508353a85380
private theorem box36653_12_gram148_checked : box36653_12_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram147_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram148_run (by decide +kernel)

private def box36653_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram147_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_12_gram149_run0 : Option (Grid 11) := box36653_12_gram149_run0Rows.map Grid.ofRows
private theorem box36653_12_gram149_run0_eq : (box36653_12_gram147_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_12_gram149_run0 := by decide +kernel

private theorem box36653_12_gram149_run : box36653_12_gram147_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_12_gram149_run0 :=
  box36653_12_gram149_run0_eq

def box36653_12_gram149 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_12_gram149_checked : box36653_12_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram147_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram149_run (by decide +kernel)

def box36653_12_gram147 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram148 box36653_12_gram149
private theorem box36653_12_gram147_checked : box36653_12_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram145_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram147_run box36653_12_gram147_left_eq box36653_12_gram147_right_eq box36653_12_gram148_checked box36653_12_gram149_checked

def box36653_12_gram145 : Tree 11 := .split 2 0x53103180 0 5 (75534551577465) box36653_12_gram146 box36653_12_gram147
private theorem box36653_12_gram145_checked : box36653_12_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram144_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram145_run box36653_12_gram145_left_eq box36653_12_gram145_right_eq box36653_12_gram146_checked box36653_12_gram147_checked

private def box36653_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram144_right.bind (run row36653Orientation.signs 8 0x421053a8a38443805360428640836582438032605310821060834083438031808130))).map Grid.toRows)
private def box36653_12_gram150_run0 : Option (Grid 11) := box36653_12_gram150_run0Rows.map Grid.ofRows
private theorem box36653_12_gram150_run0_eq : (box36653_12_gram144_right.bind (run row36653Orientation.signs 8 0x421053a8a38443805360428640836582438032605310821060834083438031808130)) = box36653_12_gram150_run0 := by decide +kernel

private def box36653_12_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram150_run0.bind (run row36653Orientation.signs 8 0x421053a8a384438053604286408365824380))).map Grid.toRows)
private def box36653_12_gram150_run8 : Option (Grid 11) := box36653_12_gram150_run8Rows.map Grid.ofRows
private theorem box36653_12_gram150_run8_eq : (box36653_12_gram150_run0.bind (run row36653Orientation.signs 8 0x421053a8a384438053604286408365824380)) = box36653_12_gram150_run8 := by decide +kernel

private def box36653_12_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram150_run8.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_12_gram150_run16 : Option (Grid 11) := box36653_12_gram150_run16Rows.map Grid.ofRows
private theorem box36653_12_gram150_run16_eq : (box36653_12_gram150_run8.bind (run row36653Orientation.signs 1 0x4210)) = box36653_12_gram150_run16 := by decide +kernel

private theorem box36653_12_gram150_run : box36653_12_gram144_right.bind (run row36653Orientation.signs 17 0x421053a8a38443805360428640836582438032605310821060834083438031808130) = box36653_12_gram150_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x421053a8a38443805360428640836582438032605310821060834083438031808130 box36653_12_gram150_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x421053a8a384438053604286408365824380 box36653_12_gram150_run8_eq (box36653_12_gram150_run16_eq))

private def box36653_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram150_run16 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram150_left : Option (Grid 11) := box36653_12_gram150_leftRows.map Grid.ofRows
private theorem box36653_12_gram150_left_eq : splitChild? row36653Orientation.signs box36653_12_gram150_run16 0 0 5 8 (-75534551577466) false = box36653_12_gram150_left := by decide +kernel

private def box36653_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram150_run16 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram150_right : Option (Grid 11) := box36653_12_gram150_rightRows.map Grid.ofRows
private theorem box36653_12_gram150_right_eq : splitChild? row36653Orientation.signs box36653_12_gram150_run16 0 0 5 8 (-75534551577466) true = box36653_12_gram150_right := by decide +kernel

private def box36653_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram150_left.bind (run row36653Orientation.signs 8 0x205353626532503232513160635061502150653053a8508361526052a342653053a8a2855083))).map Grid.toRows)
private def box36653_12_gram151_run0 : Option (Grid 11) := box36653_12_gram151_run0Rows.map Grid.ofRows
private theorem box36653_12_gram151_run0_eq : (box36653_12_gram150_left.bind (run row36653Orientation.signs 8 0x205353626532503232513160635061502150653053a8508361526052a342653053a8a2855083)) = box36653_12_gram151_run0 := by decide +kernel

private def box36653_12_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram151_run0.bind (run row36653Orientation.signs 8 0x205353626532503232513160635061502150653053a8))).map Grid.toRows)
private def box36653_12_gram151_run8 : Option (Grid 11) := box36653_12_gram151_run8Rows.map Grid.ofRows
private theorem box36653_12_gram151_run8_eq : (box36653_12_gram151_run0.bind (run row36653Orientation.signs 8 0x205353626532503232513160635061502150653053a8)) = box36653_12_gram151_run8 := by decide +kernel

private def box36653_12_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram151_run8.bind (run row36653Orientation.signs 3 0x205353626532))).map Grid.toRows)
private def box36653_12_gram151_run16 : Option (Grid 11) := box36653_12_gram151_run16Rows.map Grid.ofRows
private theorem box36653_12_gram151_run16_eq : (box36653_12_gram151_run8.bind (run row36653Orientation.signs 3 0x205353626532)) = box36653_12_gram151_run16 := by decide +kernel

private theorem box36653_12_gram151_run : box36653_12_gram150_left.bind (run row36653Orientation.signs 19 0x205353626532503232513160635061502150653053a8508361526052a342653053a8a2855083) = box36653_12_gram151_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x205353626532503232513160635061502150653053a8508361526052a342653053a8a2855083 box36653_12_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x205353626532503232513160635061502150653053a8 box36653_12_gram151_run8_eq (box36653_12_gram151_run16_eq))

def box36653_12_gram151 : Tree 11 := .close 19 0x205353626532503232513160635061502150653053a8508361526052a342653053a8a2855083
private theorem box36653_12_gram151_checked : box36653_12_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram150_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram151_run (by decide +kernel)

private def box36653_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram150_right.bind (run row36653Orientation.signs 4 0x835053a8a3855083))).map Grid.toRows)
private def box36653_12_gram152_run0 : Option (Grid 11) := box36653_12_gram152_run0Rows.map Grid.ofRows
private theorem box36653_12_gram152_run0_eq : (box36653_12_gram150_right.bind (run row36653Orientation.signs 4 0x835053a8a3855083)) = box36653_12_gram152_run0 := by decide +kernel

private theorem box36653_12_gram152_run : box36653_12_gram150_right.bind (run row36653Orientation.signs 4 0x835053a8a3855083) = box36653_12_gram152_run0 :=
  box36653_12_gram152_run0_eq

def box36653_12_gram152 : Tree 11 := .close 4 0x835053a8a3855083
private theorem box36653_12_gram152_checked : box36653_12_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram150_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram152_run (by decide +kernel)

def box36653_12_gram150 : Tree 11 := .split 17 0x421053a8a38443805360428640836582438032605310821060834083438031808130 5 8 (-75534551577466) box36653_12_gram151 box36653_12_gram152
private theorem box36653_12_gram150_checked : box36653_12_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram144_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram150_run box36653_12_gram150_left_eq box36653_12_gram150_right_eq box36653_12_gram151_checked box36653_12_gram152_checked

def box36653_12_gram144 : Tree 11 := .split 1 0x2150 0 8 (174951694146125) box36653_12_gram145 box36653_12_gram150
private theorem box36653_12_gram144_checked : box36653_12_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram142_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram144_run box36653_12_gram144_left_eq box36653_12_gram144_right_eq box36653_12_gram145_checked box36653_12_gram150_checked

def box36653_12_gram142 : Tree 11 := .split 1 0x53a8 0 5 (50680265935300) box36653_12_gram143 box36653_12_gram144
private theorem box36653_12_gram142_checked : box36653_12_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram141_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram142_run box36653_12_gram142_left_eq box36653_12_gram142_right_eq box36653_12_gram143_checked box36653_12_gram144_checked

private def box36653_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram141_right.bind (run row36653Orientation.signs 3 0x508353a8a285))).map Grid.toRows)
private def box36653_12_gram153_run0 : Option (Grid 11) := box36653_12_gram153_run0Rows.map Grid.ofRows
private theorem box36653_12_gram153_run0_eq : (box36653_12_gram141_right.bind (run row36653Orientation.signs 3 0x508353a8a285)) = box36653_12_gram153_run0 := by decide +kernel

private theorem box36653_12_gram153_run : box36653_12_gram141_right.bind (run row36653Orientation.signs 3 0x508353a8a285) = box36653_12_gram153_run0 :=
  box36653_12_gram153_run0_eq

private def box36653_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram153_run0 0 0 0 5 (56531141735335) false).map Grid.toRows)
private def box36653_12_gram153_left : Option (Grid 11) := box36653_12_gram153_leftRows.map Grid.ofRows
private theorem box36653_12_gram153_left_eq : splitChild? row36653Orientation.signs box36653_12_gram153_run0 0 0 0 5 (56531141735335) false = box36653_12_gram153_left := by decide +kernel

private def box36653_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram153_run0 0 0 0 5 (56531141735335) true).map Grid.toRows)
private def box36653_12_gram153_right : Option (Grid 11) := box36653_12_gram153_rightRows.map Grid.ofRows
private theorem box36653_12_gram153_right_eq : splitChild? row36653Orientation.signs box36653_12_gram153_run0 0 0 0 5 (56531141735335) true = box36653_12_gram153_right := by decide +kernel

private def box36653_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram153_left.bind (run row36653Orientation.signs 4 0x8053538085305320))).map Grid.toRows)
private def box36653_12_gram154_run0 : Option (Grid 11) := box36653_12_gram154_run0Rows.map Grid.ofRows
private theorem box36653_12_gram154_run0_eq : (box36653_12_gram153_left.bind (run row36653Orientation.signs 4 0x8053538085305320)) = box36653_12_gram154_run0 := by decide +kernel

private theorem box36653_12_gram154_run : box36653_12_gram153_left.bind (run row36653Orientation.signs 4 0x8053538085305320) = box36653_12_gram154_run0 :=
  box36653_12_gram154_run0_eq

def box36653_12_gram154 : Tree 11 := .close 4 0x8053538085305320
private theorem box36653_12_gram154_checked : box36653_12_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram154_run (by decide +kernel)

private def box36653_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram153_right.bind (run row36653Orientation.signs 8 0x815282108152821081528210815282102150))).map Grid.toRows)
private def box36653_12_gram155_run0 : Option (Grid 11) := box36653_12_gram155_run0Rows.map Grid.ofRows
private theorem box36653_12_gram155_run0_eq : (box36653_12_gram153_right.bind (run row36653Orientation.signs 8 0x815282108152821081528210815282102150)) = box36653_12_gram155_run0 := by decide +kernel

private def box36653_12_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram155_run0.bind (run row36653Orientation.signs 1 0x8152))).map Grid.toRows)
private def box36653_12_gram155_run8 : Option (Grid 11) := box36653_12_gram155_run8Rows.map Grid.ofRows
private theorem box36653_12_gram155_run8_eq : (box36653_12_gram155_run0.bind (run row36653Orientation.signs 1 0x8152)) = box36653_12_gram155_run8 := by decide +kernel

private theorem box36653_12_gram155_run : box36653_12_gram153_right.bind (run row36653Orientation.signs 9 0x815282108152821081528210815282102150) = box36653_12_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x815282108152821081528210815282102150 box36653_12_gram155_run0_eq (box36653_12_gram155_run8_eq)

private def box36653_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram155_run8 0 0 0 8 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram155_left : Option (Grid 11) := box36653_12_gram155_leftRows.map Grid.ofRows
private theorem box36653_12_gram155_left_eq : splitChild? row36653Orientation.signs box36653_12_gram155_run8 0 0 0 8 (174951694146125) false = box36653_12_gram155_left := by decide +kernel

private def box36653_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram155_run8 0 0 0 8 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram155_right : Option (Grid 11) := box36653_12_gram155_rightRows.map Grid.ofRows
private theorem box36653_12_gram155_right_eq : splitChild? row36653Orientation.signs box36653_12_gram155_run8 0 0 0 8 (174951694146125) true = box36653_12_gram155_right := by decide +kernel

private def box36653_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram155_left.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150a3855083408381524051548053808210))).map Grid.toRows)
private def box36653_12_gram156_run0 : Option (Grid 11) := box36653_12_gram156_run0Rows.map Grid.ofRows
private theorem box36653_12_gram156_run0_eq : (box36653_12_gram155_left.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150a3855083408381524051548053808210)) = box36653_12_gram156_run0 := by decide +kernel

private def box36653_12_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram156_run0.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150))).map Grid.toRows)
private def box36653_12_gram156_run8 : Option (Grid 11) := box36653_12_gram156_run8Rows.map Grid.ofRows
private theorem box36653_12_gram156_run8_eq : (box36653_12_gram156_run0.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150)) = box36653_12_gram156_run8 := by decide +kernel

private def box36653_12_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram156_run8.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a0835083))).map Grid.toRows)
private def box36653_12_gram156_run16 : Option (Grid 11) := box36653_12_gram156_run16Rows.map Grid.ofRows
private theorem box36653_12_gram156_run16_eq : (box36653_12_gram156_run8.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a0835083)) = box36653_12_gram156_run16 := by decide +kernel

private def box36653_12_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram156_run16.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a0))).map Grid.toRows)
private def box36653_12_gram156_run24 : Option (Grid 11) := box36653_12_gram156_run24Rows.map Grid.ofRows
private theorem box36653_12_gram156_run24_eq : (box36653_12_gram156_run16.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a0)) = box36653_12_gram156_run24 := by decide +kernel

private def box36653_12_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram156_run24.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a340))).map Grid.toRows)
private def box36653_12_gram156_run32 : Option (Grid 11) := box36653_12_gram156_run32Rows.map Grid.ofRows
private theorem box36653_12_gram156_run32_eq : (box36653_12_gram156_run24.bind (run row36653Orientation.signs 8 0x40a54083a0434051504154a04380a340)) = box36653_12_gram156_run32 := by decide +kernel

private theorem box36653_12_gram156_run : box36653_12_gram155_left.bind (run row36653Orientation.signs 40 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150a3855083408381524051548053808210) = box36653_12_gram156_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150a3855083408381524051548053808210 box36653_12_gram156_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150 box36653_12_gram156_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a0835083 box36653_12_gram156_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a0 box36653_12_gram156_run24_eq (box36653_12_gram156_run32_eq))))

def box36653_12_gram156 : Tree 11 := .close 40 0x40a54083a0434051504154a04380a3405410a0544083a043a05254a1405154a04380a285405154a08210a185a08350834083a052405154805380438081502150a3855083408381524051548053808210
private theorem box36653_12_gram156_checked : box36653_12_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram156_run (by decide +kernel)

private theorem box36653_12_gram157_run : box36653_12_gram155_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram155_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram155_right

private def box36653_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram155_right 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram157_left : Option (Grid 11) := box36653_12_gram157_leftRows.map Grid.ofRows
private theorem box36653_12_gram157_left_eq : splitChild? row36653Orientation.signs box36653_12_gram155_right 0 0 5 8 (-25825980293136) false = box36653_12_gram157_left := by decide +kernel

private def box36653_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram155_right 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram157_right : Option (Grid 11) := box36653_12_gram157_rightRows.map Grid.ofRows
private theorem box36653_12_gram157_right_eq : splitChild? row36653Orientation.signs box36653_12_gram155_right 0 0 5 8 (-25825980293136) true = box36653_12_gram157_right := by decide +kernel

private def box36653_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram157_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_12_gram158_run0 : Option (Grid 11) := box36653_12_gram158_run0Rows.map Grid.ofRows
private theorem box36653_12_gram158_run0_eq : (box36653_12_gram157_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_12_gram158_run0 := by decide +kernel

private theorem box36653_12_gram158_run : box36653_12_gram157_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_12_gram158_run0 :=
  box36653_12_gram158_run0_eq

def box36653_12_gram158 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_12_gram158_checked : box36653_12_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram157_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram158_run (by decide +kernel)

private def box36653_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram157_right.bind (run row36653Orientation.signs 8 0x3085508380535380853053a850835380))).map Grid.toRows)
private def box36653_12_gram159_run0 : Option (Grid 11) := box36653_12_gram159_run0Rows.map Grid.ofRows
private theorem box36653_12_gram159_run0_eq : (box36653_12_gram157_right.bind (run row36653Orientation.signs 8 0x3085508380535380853053a850835380)) = box36653_12_gram159_run0 := by decide +kernel

private theorem box36653_12_gram159_run : box36653_12_gram157_right.bind (run row36653Orientation.signs 8 0x3085508380535380853053a850835380) = box36653_12_gram159_run0 :=
  box36653_12_gram159_run0_eq

def box36653_12_gram159 : Tree 11 := .close 8 0x3085508380535380853053a850835380
private theorem box36653_12_gram159_checked : box36653_12_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram157_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram159_run (by decide +kernel)

def box36653_12_gram157 : Tree 11 := .split 0 0x0 5 8 (-25825980293136) box36653_12_gram158 box36653_12_gram159
private theorem box36653_12_gram157_checked : box36653_12_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram157_run box36653_12_gram157_left_eq box36653_12_gram157_right_eq box36653_12_gram158_checked box36653_12_gram159_checked

def box36653_12_gram155 : Tree 11 := .split 9 0x815282108152821081528210815282102150 0 8 (174951694146125) box36653_12_gram156 box36653_12_gram157
private theorem box36653_12_gram155_checked : box36653_12_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram155_run box36653_12_gram155_left_eq box36653_12_gram155_right_eq box36653_12_gram156_checked box36653_12_gram157_checked

def box36653_12_gram153 : Tree 11 := .split 3 0x508353a8a285 0 5 (56531141735335) box36653_12_gram154 box36653_12_gram155
private theorem box36653_12_gram153_checked : box36653_12_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram153_run box36653_12_gram153_left_eq box36653_12_gram153_right_eq box36653_12_gram154_checked box36653_12_gram155_checked

def box36653_12_gram141 : Tree 11 := .split 3 0x608340838130 5 8 (-50680265935301) box36653_12_gram142 box36653_12_gram153
private theorem box36653_12_gram141_checked : box36653_12_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram141_run box36653_12_gram141_left_eq box36653_12_gram141_right_eq box36653_12_gram142_checked box36653_12_gram153_checked

def box36653_12_gram127 : Tree 11 := .split 0 0x0 0 8 (150097408503960) box36653_12_gram128 box36653_12_gram141
private theorem box36653_12_gram127_checked : box36653_12_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram65_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram127_run box36653_12_gram127_left_eq box36653_12_gram127_right_eq box36653_12_gram128_checked box36653_12_gram141_checked

def box36653_12_gram65 : Tree 11 := .split 0 0x0 5 8 (-100388837219631) box36653_12_gram66 box36653_12_gram127
theorem box36653_12_gram65_checked : box36653_12_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram65_run box36653_12_gram65_left_eq box36653_12_gram65_right_eq box36653_12_gram66_checked box36653_12_gram127_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

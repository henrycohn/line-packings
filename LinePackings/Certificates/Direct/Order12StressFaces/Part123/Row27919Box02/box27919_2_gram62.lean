module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_2_gram62_run : box27919_2_gram28_right.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram28_right :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram28_right

private def box27919_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram28_right 0 0 3 7 (86682027774670) false).map Grid.toRows)
private def box27919_2_gram62_left : Option (Grid 12) := box27919_2_gram62_leftRows.map Grid.ofRows
private theorem box27919_2_gram62_left_eq : splitChild? row27919Orientation.signs box27919_2_gram28_right 0 0 3 7 (86682027774670) false = box27919_2_gram62_left := by decide +kernel

private def box27919_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram28_right 0 0 3 7 (86682027774670) true).map Grid.toRows)
private def box27919_2_gram62_right : Option (Grid 12) := box27919_2_gram62_rightRows.map Grid.ofRows
private theorem box27919_2_gram62_right_eq : splitChild? row27919Orientation.signs box27919_2_gram28_right 0 0 3 7 (86682027774670) true = box27919_2_gram62_right := by decide +kernel

private theorem box27919_2_gram63_run : box27919_2_gram62_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram62_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram62_left

private def box27919_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram62_left 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27919_2_gram63_left : Option (Grid 12) := box27919_2_gram63_leftRows.map Grid.ofRows
private theorem box27919_2_gram63_left_eq : splitChild? row27919Orientation.signs box27919_2_gram62_left 0 0 1 7 (-86682027774671) false = box27919_2_gram63_left := by decide +kernel

private def box27919_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram62_left 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27919_2_gram63_right : Option (Grid 12) := box27919_2_gram63_rightRows.map Grid.ofRows
private theorem box27919_2_gram63_right_eq : splitChild? row27919Orientation.signs box27919_2_gram62_left 0 0 1 7 (-86682027774671) true = box27919_2_gram63_right := by decide +kernel

private def box27919_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram63_left.bind (run row27919Orientation.signs 8 0x43509783502121303210213054713271))).map Grid.toRows)
private def box27919_2_gram64_run0 : Option (Grid 12) := box27919_2_gram64_run0Rows.map Grid.ofRows
private theorem box27919_2_gram64_run0_eq : (box27919_2_gram63_left.bind (run row27919Orientation.signs 8 0x43509783502121303210213054713271)) = box27919_2_gram64_run0 := by decide +kernel

private theorem box27919_2_gram64_run : box27919_2_gram63_left.bind (run row27919Orientation.signs 8 0x43509783502121303210213054713271) = box27919_2_gram64_run0 :=
  box27919_2_gram64_run0_eq

private def box27919_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram64_run0 0 0 1 7 (-98503444083135) false).map Grid.toRows)
private def box27919_2_gram64_left : Option (Grid 12) := box27919_2_gram64_leftRows.map Grid.ofRows
private theorem box27919_2_gram64_left_eq : splitChild? row27919Orientation.signs box27919_2_gram64_run0 0 0 1 7 (-98503444083135) false = box27919_2_gram64_left := by decide +kernel

private def box27919_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram64_run0 0 0 1 7 (-98503444083135) true).map Grid.toRows)
private def box27919_2_gram64_right : Option (Grid 12) := box27919_2_gram64_rightRows.map Grid.ofRows
private theorem box27919_2_gram64_right_eq : splitChild? row27919Orientation.signs box27919_2_gram64_run0 0 0 1 7 (-98503444083135) true = box27919_2_gram64_right := by decide +kernel

private def box27919_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram64_left.bind (run row27919Orientation.signs 16 0x9840321080735341403121303210437143502130b175b7815471827132717031))).map Grid.toRows)
private def box27919_2_gram65_run0 : Option (Grid 12) := box27919_2_gram65_run0Rows.map Grid.ofRows
private theorem box27919_2_gram65_run0_eq : (box27919_2_gram64_left.bind (run row27919Orientation.signs 16 0x9840321080735341403121303210437143502130b175b7815471827132717031)) = box27919_2_gram65_run0 := by decide +kernel

private theorem box27919_2_gram65_run : box27919_2_gram64_left.bind (run row27919Orientation.signs 16 0x9840321080735341403121303210437143502130b175b7815471827132717031) = box27919_2_gram65_run0 :=
  box27919_2_gram65_run0_eq

private def box27919_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram65_run0 0 0 3 7 (74860611466206) false).map Grid.toRows)
private def box27919_2_gram65_left : Option (Grid 12) := box27919_2_gram65_leftRows.map Grid.ofRows
private theorem box27919_2_gram65_left_eq : splitChild? row27919Orientation.signs box27919_2_gram65_run0 0 0 3 7 (74860611466206) false = box27919_2_gram65_left := by decide +kernel

private def box27919_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram65_run0 0 0 3 7 (74860611466206) true).map Grid.toRows)
private def box27919_2_gram65_right : Option (Grid 12) := box27919_2_gram65_rightRows.map Grid.ofRows
private theorem box27919_2_gram65_right_eq : splitChild? row27919Orientation.signs box27919_2_gram65_run0 0 0 3 7 (74860611466206) true = box27919_2_gram65_right := by decide +kernel

private def box27919_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram65_left.bind (run row27919Orientation.signs 26 0x431040a990a4a062a295608452739453a2539253a5438471a54153414031a394a194527391738173907380739753945343717031))).map Grid.toRows)
private def box27919_2_gram66_run0 : Option (Grid 12) := box27919_2_gram66_run0Rows.map Grid.ofRows
private theorem box27919_2_gram66_run0_eq : (box27919_2_gram65_left.bind (run row27919Orientation.signs 26 0x431040a990a4a062a295608452739453a2539253a5438471a54153414031a394a194527391738173907380739753945343717031)) = box27919_2_gram66_run0 := by decide +kernel

private theorem box27919_2_gram66_run : box27919_2_gram65_left.bind (run row27919Orientation.signs 26 0x431040a990a4a062a295608452739453a2539253a5438471a54153414031a394a194527391738173907380739753945343717031) = box27919_2_gram66_run0 :=
  box27919_2_gram66_run0_eq

def box27919_2_gram66 : Tree 12 := .close 26 0x431040a990a4a062a295608452739453a2539253a5438471a54153414031a394a194527391738173907380739753945343717031
private theorem box27919_2_gram66_checked : box27919_2_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram66_run (by decide +kernel)

private def box27919_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram65_right.bind (run row27919Orientation.signs 32 0x92a696a4a2649453925364829620321064a992b68273b28142515321648021309620321092b6968382738073925390536352b1527032b2815271213063203210608484714031502121309873827381738073507397539453437132717031))).map Grid.toRows)
private def box27919_2_gram67_run0 : Option (Grid 12) := box27919_2_gram67_run0Rows.map Grid.ofRows
private theorem box27919_2_gram67_run0_eq : (box27919_2_gram65_right.bind (run row27919Orientation.signs 32 0x92a696a4a2649453925364829620321064a992b68273b28142515321648021309620321092b6968382738073925390536352b1527032b2815271213063203210608484714031502121309873827381738073507397539453437132717031)) = box27919_2_gram67_run0 := by decide +kernel

private def box27919_2_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram67_run0.bind (run row27919Orientation.signs 15 0x92a696a4a2649453925364829620321064a992b68273b281425153216480))).map Grid.toRows)
private def box27919_2_gram67_run32 : Option (Grid 12) := box27919_2_gram67_run32Rows.map Grid.ofRows
private theorem box27919_2_gram67_run32_eq : (box27919_2_gram67_run0.bind (run row27919Orientation.signs 15 0x92a696a4a2649453925364829620321064a992b68273b281425153216480)) = box27919_2_gram67_run32 := by decide +kernel

private theorem box27919_2_gram67_run : box27919_2_gram65_right.bind (run row27919Orientation.signs 47 0x92a696a4a2649453925364829620321064a992b68273b28142515321648021309620321092b6968382738073925390536352b1527032b2815271213063203210608484714031502121309873827381738073507397539453437132717031) = box27919_2_gram67_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0x92a696a4a2649453925364829620321064a992b68273b28142515321648021309620321092b6968382738073925390536352b1527032b2815271213063203210608484714031502121309873827381738073507397539453437132717031 box27919_2_gram67_run0_eq (box27919_2_gram67_run32_eq)

def box27919_2_gram67 : Tree 12 := .close 47 0x92a696a4a2649453925364829620321064a992b68273b28142515321648021309620321092b6968382738073925390536352b1527032b2815271213063203210608484714031502121309873827381738073507397539453437132717031
private theorem box27919_2_gram67_checked : box27919_2_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram67_run (by decide +kernel)

def box27919_2_gram65 : Tree 12 := .split 16 0x9840321080735341403121303210437143502130b175b7815471827132717031 3 7 (74860611466206) box27919_2_gram66 box27919_2_gram67
private theorem box27919_2_gram65_checked : box27919_2_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram65_run box27919_2_gram65_left_eq box27919_2_gram65_right_eq box27919_2_gram66_checked box27919_2_gram67_checked

private def box27919_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram64_right.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031))).map Grid.toRows)
private def box27919_2_gram68_run0 : Option (Grid 12) := box27919_2_gram68_run0Rows.map Grid.ofRows
private theorem box27919_2_gram68_run0_eq : (box27919_2_gram64_right.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031)) = box27919_2_gram68_run0 := by decide +kernel

private theorem box27919_2_gram68_run : box27919_2_gram64_right.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031) = box27919_2_gram68_run0 :=
  box27919_2_gram68_run0_eq

private def box27919_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram68_run0 0 0 3 7 (74860611466206) false).map Grid.toRows)
private def box27919_2_gram68_left : Option (Grid 12) := box27919_2_gram68_leftRows.map Grid.ofRows
private theorem box27919_2_gram68_left_eq : splitChild? row27919Orientation.signs box27919_2_gram68_run0 0 0 3 7 (74860611466206) false = box27919_2_gram68_left := by decide +kernel

private def box27919_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram68_run0 0 0 3 7 (74860611466206) true).map Grid.toRows)
private def box27919_2_gram68_right : Option (Grid 12) := box27919_2_gram68_rightRows.map Grid.ofRows
private theorem box27919_2_gram68_right_eq : splitChild? row27919Orientation.signs box27919_2_gram68_run0 0 0 3 7 (74860611466206) true = box27919_2_gram68_right := by decide +kernel

private def box27919_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram68_left.bind (run row27919Orientation.signs 17 0x32a5a395a593a543a352a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_2_gram69_run0 : Option (Grid 12) := box27919_2_gram69_run0Rows.map Grid.ofRows
private theorem box27919_2_gram69_run0_eq : (box27919_2_gram68_left.bind (run row27919Orientation.signs 17 0x32a5a395a593a543a352a395a5745273a79153413270a19491739753945343717031)) = box27919_2_gram69_run0 := by decide +kernel

private theorem box27919_2_gram69_run : box27919_2_gram68_left.bind (run row27919Orientation.signs 17 0x32a5a395a593a543a352a395a5745273a79153413270a19491739753945343717031) = box27919_2_gram69_run0 :=
  box27919_2_gram69_run0_eq

def box27919_2_gram69 : Tree 12 := .close 17 0x32a5a395a593a543a352a395a5745273a79153413270a19491739753945343717031
private theorem box27919_2_gram69_checked : box27919_2_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram69_run (by decide +kernel)

private def box27919_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram68_right.bind (run row27919Orientation.signs 32 0xa09550a3a053a543a592a062a532502192a5a395a2539253a5433210a3955273a54321303210a574a7912130a394a19460849173907394538471534197839873817380739753437132717031))).map Grid.toRows)
private def box27919_2_gram70_run0 : Option (Grid 12) := box27919_2_gram70_run0Rows.map Grid.ofRows
private theorem box27919_2_gram70_run0_eq : (box27919_2_gram68_right.bind (run row27919Orientation.signs 32 0xa09550a3a053a543a592a062a532502192a5a395a2539253a5433210a3955273a54321303210a574a7912130a394a19460849173907394538471534197839873817380739753437132717031)) = box27919_2_gram70_run0 := by decide +kernel

private def box27919_2_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram70_run0.bind (run row27919Orientation.signs 6 0xa09550a3a053a543a592a062))).map Grid.toRows)
private def box27919_2_gram70_run32 : Option (Grid 12) := box27919_2_gram70_run32Rows.map Grid.ofRows
private theorem box27919_2_gram70_run32_eq : (box27919_2_gram70_run0.bind (run row27919Orientation.signs 6 0xa09550a3a053a543a592a062)) = box27919_2_gram70_run32 := by decide +kernel

private theorem box27919_2_gram70_run : box27919_2_gram68_right.bind (run row27919Orientation.signs 38 0xa09550a3a053a543a592a062a532502192a5a395a2539253a5433210a3955273a54321303210a574a7912130a394a19460849173907394538471534197839873817380739753437132717031) = box27919_2_gram70_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa09550a3a053a543a592a062a532502192a5a395a2539253a5433210a3955273a54321303210a574a7912130a394a19460849173907394538471534197839873817380739753437132717031 box27919_2_gram70_run0_eq (box27919_2_gram70_run32_eq)

def box27919_2_gram70 : Tree 12 := .close 38 0xa09550a3a053a543a592a062a532502192a5a395a2539253a5433210a3955273a54321303210a574a7912130a394a19460849173907394538471534197839873817380739753437132717031
private theorem box27919_2_gram70_checked : box27919_2_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram70_run (by decide +kernel)

def box27919_2_gram68 : Tree 12 := .split 7 0x9840534140318073547143717031 3 7 (74860611466206) box27919_2_gram69 box27919_2_gram70
private theorem box27919_2_gram68_checked : box27919_2_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram64_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram68_run box27919_2_gram68_left_eq box27919_2_gram68_right_eq box27919_2_gram69_checked box27919_2_gram70_checked

def box27919_2_gram64 : Tree 12 := .split 8 0x43509783502121303210213054713271 1 7 (-98503444083135) box27919_2_gram65 box27919_2_gram68
private theorem box27919_2_gram64_checked : box27919_2_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram64_run box27919_2_gram64_left_eq box27919_2_gram64_right_eq box27919_2_gram65_checked box27919_2_gram68_checked

private def box27919_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram63_right.bind (run row27919Orientation.signs 4 0x9783854143755471))).map Grid.toRows)
private def box27919_2_gram71_run0 : Option (Grid 12) := box27919_2_gram71_run0Rows.map Grid.ofRows
private theorem box27919_2_gram71_run0_eq : (box27919_2_gram63_right.bind (run row27919Orientation.signs 4 0x9783854143755471)) = box27919_2_gram71_run0 := by decide +kernel

private theorem box27919_2_gram71_run : box27919_2_gram63_right.bind (run row27919Orientation.signs 4 0x9783854143755471) = box27919_2_gram71_run0 :=
  box27919_2_gram71_run0_eq

private def box27919_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram71_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27919_2_gram71_left : Option (Grid 12) := box27919_2_gram71_leftRows.map Grid.ofRows
private theorem box27919_2_gram71_left_eq : splitChild? row27919Orientation.signs box27919_2_gram71_run0 0 0 1 7 (-74860611466207) false = box27919_2_gram71_left := by decide +kernel

private def box27919_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram71_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27919_2_gram71_right : Option (Grid 12) := box27919_2_gram71_rightRows.map Grid.ofRows
private theorem box27919_2_gram71_right_eq : splitChild? row27919Orientation.signs box27919_2_gram71_run0 0 0 1 7 (-74860611466207) true = box27919_2_gram71_right := by decide +kernel

private def box27919_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram71_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031))).map Grid.toRows)
private def box27919_2_gram72_run0 : Option (Grid 12) := box27919_2_gram72_run0Rows.map Grid.ofRows
private theorem box27919_2_gram72_run0_eq : (box27919_2_gram71_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031)) = box27919_2_gram72_run0 := by decide +kernel

private theorem box27919_2_gram72_run : box27919_2_gram71_left.bind (run row27919Orientation.signs 7 0x9840534140318073547143717031) = box27919_2_gram72_run0 :=
  box27919_2_gram72_run0_eq

private def box27919_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram72_run0 0 0 3 7 (74860611466206) false).map Grid.toRows)
private def box27919_2_gram72_left : Option (Grid 12) := box27919_2_gram72_leftRows.map Grid.ofRows
private theorem box27919_2_gram72_left_eq : splitChild? row27919Orientation.signs box27919_2_gram72_run0 0 0 3 7 (74860611466206) false = box27919_2_gram72_left := by decide +kernel

private def box27919_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram72_run0 0 0 3 7 (74860611466206) true).map Grid.toRows)
private def box27919_2_gram72_right : Option (Grid 12) := box27919_2_gram72_rightRows.map Grid.ofRows
private theorem box27919_2_gram72_right_eq : splitChild? row27919Orientation.signs box27919_2_gram72_run0 0 0 3 7 (74860611466206) true = box27919_2_gram72_right := by decide +kernel

private def box27919_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram72_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a253a352a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_2_gram73_run0 : Option (Grid 12) := box27919_2_gram73_run0Rows.map Grid.ofRows
private theorem box27919_2_gram73_run0_eq : (box27919_2_gram72_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a253a352a5745273a79153413270a19491739753945343717031)) = box27919_2_gram73_run0 := by decide +kernel

private theorem box27919_2_gram73_run : box27919_2_gram72_left.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a253a352a5745273a79153413270a19491739753945343717031) = box27919_2_gram73_run0 :=
  box27919_2_gram73_run0_eq

def box27919_2_gram73 : Tree 12 := .close 18 0x32a5a395a574a793a593a253a352a5745273a79153413270a19491739753945343717031
private theorem box27919_2_gram73_checked : box27919_2_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram73_run (by decide +kernel)

private def box27919_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram72_right.bind (run row27919Orientation.signs 13 0xa574a791a1949173945353413270978398739753437132717031))).map Grid.toRows)
private def box27919_2_gram74_run0 : Option (Grid 12) := box27919_2_gram74_run0Rows.map Grid.ofRows
private theorem box27919_2_gram74_run0_eq : (box27919_2_gram72_right.bind (run row27919Orientation.signs 13 0xa574a791a1949173945353413270978398739753437132717031)) = box27919_2_gram74_run0 := by decide +kernel

private theorem box27919_2_gram74_run : box27919_2_gram72_right.bind (run row27919Orientation.signs 13 0xa574a791a1949173945353413270978398739753437132717031) = box27919_2_gram74_run0 :=
  box27919_2_gram74_run0_eq

private def box27919_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram74_run0 0 0 1 7 (-80771319620439) false).map Grid.toRows)
private def box27919_2_gram74_left : Option (Grid 12) := box27919_2_gram74_leftRows.map Grid.ofRows
private theorem box27919_2_gram74_left_eq : splitChild? row27919Orientation.signs box27919_2_gram74_run0 0 0 1 7 (-80771319620439) false = box27919_2_gram74_left := by decide +kernel

private def box27919_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram74_run0 0 0 1 7 (-80771319620439) true).map Grid.toRows)
private def box27919_2_gram74_right : Option (Grid 12) := box27919_2_gram74_rightRows.map Grid.ofRows
private theorem box27919_2_gram74_right_eq : splitChild? row27919Orientation.signs box27919_2_gram74_run0 0 0 1 7 (-80771319620439) true = box27919_2_gram74_right := by decide +kernel

private def box27919_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram74_left.bind (run row27919Orientation.signs 16 0x32a5a395a543a3523270a395a394a57452739453a54354715371437132717031))).map Grid.toRows)
private def box27919_2_gram75_run0 : Option (Grid 12) := box27919_2_gram75_run0Rows.map Grid.ofRows
private theorem box27919_2_gram75_run0_eq : (box27919_2_gram74_left.bind (run row27919Orientation.signs 16 0x32a5a395a543a3523270a395a394a57452739453a54354715371437132717031)) = box27919_2_gram75_run0 := by decide +kernel

private theorem box27919_2_gram75_run : box27919_2_gram74_left.bind (run row27919Orientation.signs 16 0x32a5a395a543a3523270a395a394a57452739453a54354715371437132717031) = box27919_2_gram75_run0 :=
  box27919_2_gram75_run0_eq

def box27919_2_gram75 : Tree 12 := .close 16 0x32a5a395a543a3523270a395a394a57452739453a54354715371437132717031
private theorem box27919_2_gram75_checked : box27919_2_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram74_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram75_run (by decide +kernel)

private def box27919_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram74_right.bind (run row27919Orientation.signs 15 0xa354a593a543a35253413270a394a57452739453a543a791547143717031))).map Grid.toRows)
private def box27919_2_gram76_run0 : Option (Grid 12) := box27919_2_gram76_run0Rows.map Grid.ofRows
private theorem box27919_2_gram76_run0_eq : (box27919_2_gram74_right.bind (run row27919Orientation.signs 15 0xa354a593a543a35253413270a394a57452739453a543a791547143717031)) = box27919_2_gram76_run0 := by decide +kernel

private theorem box27919_2_gram76_run : box27919_2_gram74_right.bind (run row27919Orientation.signs 15 0xa354a593a543a35253413270a394a57452739453a543a791547143717031) = box27919_2_gram76_run0 :=
  box27919_2_gram76_run0_eq

def box27919_2_gram76 : Tree 12 := .close 15 0xa354a593a543a35253413270a394a57452739453a543a791547143717031
private theorem box27919_2_gram76_checked : box27919_2_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram74_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram76_run (by decide +kernel)

def box27919_2_gram74 : Tree 12 := .split 13 0xa574a791a1949173945353413270978398739753437132717031 1 7 (-80771319620439) box27919_2_gram75 box27919_2_gram76
private theorem box27919_2_gram74_checked : box27919_2_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram74_run box27919_2_gram74_left_eq box27919_2_gram74_right_eq box27919_2_gram75_checked box27919_2_gram76_checked

def box27919_2_gram72 : Tree 12 := .split 7 0x9840534140318073547143717031 3 7 (74860611466206) box27919_2_gram73 box27919_2_gram74
private theorem box27919_2_gram72_checked : box27919_2_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram72_run box27919_2_gram72_left_eq box27919_2_gram72_right_eq box27919_2_gram73_checked box27919_2_gram74_checked

private def box27919_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram71_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371))).map Grid.toRows)
private def box27919_2_gram77_run0 : Option (Grid 12) := box27919_2_gram77_run0Rows.map Grid.ofRows
private theorem box27919_2_gram77_run0_eq : (box27919_2_gram71_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371)) = box27919_2_gram77_run0 := by decide +kernel

private theorem box27919_2_gram77_run : box27919_2_gram71_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371) = box27919_2_gram77_run0 :=
  box27919_2_gram77_run0_eq

private def box27919_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram77_run0 0 0 3 7 (74860611466206) false).map Grid.toRows)
private def box27919_2_gram77_left : Option (Grid 12) := box27919_2_gram77_leftRows.map Grid.ofRows
private theorem box27919_2_gram77_left_eq : splitChild? row27919Orientation.signs box27919_2_gram77_run0 0 0 3 7 (74860611466206) false = box27919_2_gram77_left := by decide +kernel

private def box27919_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram77_run0 0 0 3 7 (74860611466206) true).map Grid.toRows)
private def box27919_2_gram77_right : Option (Grid 12) := box27919_2_gram77_rightRows.map Grid.ofRows
private theorem box27919_2_gram77_right_eq : splitChild? row27919Orientation.signs box27919_2_gram77_run0 0 0 3 7 (74860611466206) true = box27919_2_gram77_right := by decide +kernel

private theorem box27919_2_gram78_run : box27919_2_gram77_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram77_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram77_left

private def box27919_2_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram77_left 0 0 1 7 (-68949903311975) false).map Grid.toRows)
private def box27919_2_gram78_left : Option (Grid 12) := box27919_2_gram78_leftRows.map Grid.ofRows
private theorem box27919_2_gram78_left_eq : splitChild? row27919Orientation.signs box27919_2_gram77_left 0 0 1 7 (-68949903311975) false = box27919_2_gram78_left := by decide +kernel

private def box27919_2_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram77_left 0 0 1 7 (-68949903311975) true).map Grid.toRows)
private def box27919_2_gram78_right : Option (Grid 12) := box27919_2_gram78_rightRows.map Grid.ofRows
private theorem box27919_2_gram78_right_eq : splitChild? row27919Orientation.signs box27919_2_gram77_left 0 0 1 7 (-68949903311975) true = box27919_2_gram78_right := by decide +kernel

private def box27919_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram78_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_2_gram79_run0 : Option (Grid 12) := box27919_2_gram79_run0Rows.map Grid.ofRows
private theorem box27919_2_gram79_run0_eq : (box27919_2_gram78_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031)) = box27919_2_gram79_run0 := by decide +kernel

private theorem box27919_2_gram79_run : box27919_2_gram78_left.bind (run row27919Orientation.signs 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031) = box27919_2_gram79_run0 :=
  box27919_2_gram79_run0_eq

def box27919_2_gram79 : Tree 12 := .close 14 0x32a5a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_2_gram79_checked : box27919_2_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram78_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram79_run (by decide +kernel)

private def box27919_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram78_right.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_2_gram80_run0 : Option (Grid 12) := box27919_2_gram80_run0Rows.map Grid.ofRows
private theorem box27919_2_gram80_run0_eq : (box27919_2_gram78_right.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_2_gram80_run0 := by decide +kernel

private theorem box27919_2_gram80_run : box27919_2_gram78_right.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a79153413270a1949173975394535471537143717031) = box27919_2_gram80_run0 :=
  box27919_2_gram80_run0_eq

def box27919_2_gram80 : Tree 12 := .close 15 0x32a5a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_2_gram80_checked : box27919_2_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram78_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram80_run (by decide +kernel)

def box27919_2_gram78 : Tree 12 := .split 0 0x0 1 7 (-68949903311975) box27919_2_gram79 box27919_2_gram80
private theorem box27919_2_gram78_checked : box27919_2_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram77_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram78_run box27919_2_gram78_left_eq box27919_2_gram78_right_eq box27919_2_gram79_checked box27919_2_gram80_checked

private def box27919_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram77_right.bind (run row27919Orientation.signs 17 0xb785b175857382735273534140313270b78597839873857381739753537143717031))).map Grid.toRows)
private def box27919_2_gram81_run0 : Option (Grid 12) := box27919_2_gram81_run0Rows.map Grid.ofRows
private theorem box27919_2_gram81_run0_eq : (box27919_2_gram77_right.bind (run row27919Orientation.signs 17 0xb785b175857382735273534140313270b78597839873857381739753537143717031)) = box27919_2_gram81_run0 := by decide +kernel

private theorem box27919_2_gram81_run : box27919_2_gram77_right.bind (run row27919Orientation.signs 17 0xb785b175857382735273534140313270b78597839873857381739753537143717031) = box27919_2_gram81_run0 :=
  box27919_2_gram81_run0_eq

private def box27919_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram81_run0 0 0 1 7 (-68949903311975) false).map Grid.toRows)
private def box27919_2_gram81_left : Option (Grid 12) := box27919_2_gram81_leftRows.map Grid.ofRows
private theorem box27919_2_gram81_left_eq : splitChild? row27919Orientation.signs box27919_2_gram81_run0 0 0 1 7 (-68949903311975) false = box27919_2_gram81_left := by decide +kernel

private def box27919_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram81_run0 0 0 1 7 (-68949903311975) true).map Grid.toRows)
private def box27919_2_gram81_right : Option (Grid 12) := box27919_2_gram81_rightRows.map Grid.ofRows
private theorem box27919_2_gram81_right_eq : splitChild? row27919Orientation.signs box27919_2_gram81_run0 0 0 1 7 (-68949903311975) true = box27919_2_gram81_right := by decide +kernel

private def box27919_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram81_left.bind (run row27919Orientation.signs 32 0x321021b632a5a395b285b1756184a57452736182a79185718471827153416480218061b5b785b175a194917381738073945365826072b78185718471547153714371827132717031))).map Grid.toRows)
private def box27919_2_gram82_run0 : Option (Grid 12) := box27919_2_gram82_run0Rows.map Grid.ofRows
private theorem box27919_2_gram82_run0_eq : (box27919_2_gram81_left.bind (run row27919Orientation.signs 32 0x321021b632a5a395b285b1756184a57452736182a79185718471827153416480218061b5b785b175a194917381738073945365826072b78185718471547153714371827132717031)) = box27919_2_gram82_run0 := by decide +kernel

private def box27919_2_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram82_run0.bind (run row27919Orientation.signs 4 0x321021b632a5a395))).map Grid.toRows)
private def box27919_2_gram82_run32 : Option (Grid 12) := box27919_2_gram82_run32Rows.map Grid.ofRows
private theorem box27919_2_gram82_run32_eq : (box27919_2_gram82_run0.bind (run row27919Orientation.signs 4 0x321021b632a5a395)) = box27919_2_gram82_run32 := by decide +kernel

private theorem box27919_2_gram82_run : box27919_2_gram81_left.bind (run row27919Orientation.signs 36 0x321021b632a5a395b285b1756184a57452736182a79185718471827153416480218061b5b785b175a194917381738073945365826072b78185718471547153714371827132717031) = box27919_2_gram82_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0x321021b632a5a395b285b1756184a57452736182a79185718471827153416480218061b5b785b175a194917381738073945365826072b78185718471547153714371827132717031 box27919_2_gram82_run0_eq (box27919_2_gram82_run32_eq)

def box27919_2_gram82 : Tree 12 := .close 36 0x321021b632a5a395b285b1756184a57452736182a79185718471827153416480218061b5b785b175a194917381738073945365826072b78185718471547153714371827132717031
private theorem box27919_2_gram82_checked : box27919_2_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram82_run (by decide +kernel)

private def box27919_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram81_right.bind (run row27919Orientation.signs 32 0x312021b632a5a395b285b1756184a574827352736182a791b78185718471827153412180327061b5b175a1949173817380739453658285715471537143717031))).map Grid.toRows)
private def box27919_2_gram83_run0 : Option (Grid 12) := box27919_2_gram83_run0Rows.map Grid.ofRows
private theorem box27919_2_gram83_run0_eq : (box27919_2_gram81_right.bind (run row27919Orientation.signs 32 0x312021b632a5a395b285b1756184a574827352736182a791b78185718471827153412180327061b5b175a1949173817380739453658285715471537143717031)) = box27919_2_gram83_run0 := by decide +kernel

private theorem box27919_2_gram83_run : box27919_2_gram81_right.bind (run row27919Orientation.signs 32 0x312021b632a5a395b285b1756184a574827352736182a791b78185718471827153412180327061b5b175a1949173817380739453658285715471537143717031) = box27919_2_gram83_run0 :=
  box27919_2_gram83_run0_eq

def box27919_2_gram83 : Tree 12 := .close 32 0x312021b632a5a395b285b1756184a574827352736182a791b78185718471827153412180327061b5b175a1949173817380739453658285715471537143717031
private theorem box27919_2_gram83_checked : box27919_2_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram81_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram83_run (by decide +kernel)

def box27919_2_gram81 : Tree 12 := .split 17 0xb785b175857382735273534140313270b78597839873857381739753537143717031 1 7 (-68949903311975) box27919_2_gram82 box27919_2_gram83
private theorem box27919_2_gram81_checked : box27919_2_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram81_run box27919_2_gram81_left_eq box27919_2_gram81_right_eq box27919_2_gram82_checked box27919_2_gram83_checked

def box27919_2_gram77 : Tree 12 := .split 6 0x987191738173975354715371 3 7 (74860611466206) box27919_2_gram78 box27919_2_gram81
private theorem box27919_2_gram77_checked : box27919_2_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram77_run box27919_2_gram77_left_eq box27919_2_gram77_right_eq box27919_2_gram78_checked box27919_2_gram81_checked

def box27919_2_gram71 : Tree 12 := .split 4 0x9783854143755471 1 7 (-74860611466207) box27919_2_gram72 box27919_2_gram77
private theorem box27919_2_gram71_checked : box27919_2_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram71_run box27919_2_gram71_left_eq box27919_2_gram71_right_eq box27919_2_gram72_checked box27919_2_gram77_checked

def box27919_2_gram63 : Tree 12 := .split 0 0x0 1 7 (-86682027774671) box27919_2_gram64 box27919_2_gram71
private theorem box27919_2_gram63_checked : box27919_2_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram63_run box27919_2_gram63_left_eq box27919_2_gram63_right_eq box27919_2_gram64_checked box27919_2_gram71_checked

private def box27919_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram62_right.bind (run row27919Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27919_2_gram84_run0 : Option (Grid 12) := box27919_2_gram84_run0Rows.map Grid.ofRows
private theorem box27919_2_gram84_run0_eq : (box27919_2_gram62_right.bind (run row27919Orientation.signs 1 0x2130)) = box27919_2_gram84_run0 := by decide +kernel

private theorem box27919_2_gram84_run : box27919_2_gram62_right.bind (run row27919Orientation.signs 1 0x2130) = box27919_2_gram84_run0 :=
  box27919_2_gram84_run0_eq

private def box27919_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram84_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27919_2_gram84_left : Option (Grid 12) := box27919_2_gram84_leftRows.map Grid.ofRows
private theorem box27919_2_gram84_left_eq : splitChild? row27919Orientation.signs box27919_2_gram84_run0 0 0 1 7 (-86682027774671) false = box27919_2_gram84_left := by decide +kernel

private def box27919_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram84_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27919_2_gram84_right : Option (Grid 12) := box27919_2_gram84_rightRows.map Grid.ofRows
private theorem box27919_2_gram84_right_eq : splitChild? row27919Orientation.signs box27919_2_gram84_run0 0 0 1 7 (-86682027774671) true = box27919_2_gram84_right := by decide +kernel

private def box27919_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram84_left.bind (run row27919Orientation.signs 17 0x70325321213032106152213032102130321021303210852121303210b78182713271))).map Grid.toRows)
private def box27919_2_gram85_run0 : Option (Grid 12) := box27919_2_gram85_run0Rows.map Grid.ofRows
private theorem box27919_2_gram85_run0_eq : (box27919_2_gram84_left.bind (run row27919Orientation.signs 17 0x70325321213032106152213032102130321021303210852121303210b78182713271)) = box27919_2_gram85_run0 := by decide +kernel

private theorem box27919_2_gram85_run : box27919_2_gram84_left.bind (run row27919Orientation.signs 17 0x70325321213032106152213032102130321021303210852121303210b78182713271) = box27919_2_gram85_run0 :=
  box27919_2_gram85_run0_eq

private def box27919_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram85_run0 0 0 3 7 (98503444083134) false).map Grid.toRows)
private def box27919_2_gram85_left : Option (Grid 12) := box27919_2_gram85_leftRows.map Grid.ofRows
private theorem box27919_2_gram85_left_eq : splitChild? row27919Orientation.signs box27919_2_gram85_run0 0 0 3 7 (98503444083134) false = box27919_2_gram85_left := by decide +kernel

private def box27919_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram85_run0 0 0 3 7 (98503444083134) true).map Grid.toRows)
private def box27919_2_gram85_right : Option (Grid 12) := box27919_2_gram85_rightRows.map Grid.ofRows
private theorem box27919_2_gram85_right_eq : splitChild? row27919Orientation.signs box27919_2_gram85_run0 0 0 3 7 (98503444083134) true = box27919_2_gram85_right := by decide +kernel

private def box27919_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram85_left.bind (run row27919Orientation.signs 26 0x806363826082867263728062763263718271327160216320321021b6b175608461826152b2814081658281328573827380737031))).map Grid.toRows)
private def box27919_2_gram86_run0 : Option (Grid 12) := box27919_2_gram86_run0Rows.map Grid.ofRows
private theorem box27919_2_gram86_run0_eq : (box27919_2_gram85_left.bind (run row27919Orientation.signs 26 0x806363826082867263728062763263718271327160216320321021b6b175608461826152b2814081658281328573827380737031)) = box27919_2_gram86_run0 := by decide +kernel

private theorem box27919_2_gram86_run : box27919_2_gram85_left.bind (run row27919Orientation.signs 26 0x806363826082867263728062763263718271327160216320321021b6b175608461826152b2814081658281328573827380737031) = box27919_2_gram86_run0 :=
  box27919_2_gram86_run0_eq

def box27919_2_gram86 : Tree 12 := .close 26 0x806363826082867263728062763263718271327160216320321021b6b175608461826152b2814081658281328573827380737031
private theorem box27919_2_gram86_checked : box27919_2_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram86_run (by decide +kernel)

private def box27919_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram85_right.bind (run row27919Orientation.signs 9 0x216363826182632060848273807332717031))).map Grid.toRows)
private def box27919_2_gram87_run0 : Option (Grid 12) := box27919_2_gram87_run0Rows.map Grid.ofRows
private theorem box27919_2_gram87_run0_eq : (box27919_2_gram85_right.bind (run row27919Orientation.signs 9 0x216363826182632060848273807332717031)) = box27919_2_gram87_run0 := by decide +kernel

private theorem box27919_2_gram87_run : box27919_2_gram85_right.bind (run row27919Orientation.signs 9 0x216363826182632060848273807332717031) = box27919_2_gram87_run0 :=
  box27919_2_gram87_run0_eq

def box27919_2_gram87 : Tree 12 := .close 9 0x216363826182632060848273807332717031
private theorem box27919_2_gram87_checked : box27919_2_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram87_run (by decide +kernel)

def box27919_2_gram85 : Tree 12 := .split 17 0x70325321213032106152213032102130321021303210852121303210b78182713271 3 7 (98503444083134) box27919_2_gram86 box27919_2_gram87
private theorem box27919_2_gram85_checked : box27919_2_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram84_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram85_run box27919_2_gram85_left_eq box27919_2_gram85_right_eq box27919_2_gram86_checked box27919_2_gram87_checked

private def box27919_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram84_right.bind (run row27919Orientation.signs 6 0x978385419840807354717031))).map Grid.toRows)
private def box27919_2_gram88_run0 : Option (Grid 12) := box27919_2_gram88_run0Rows.map Grid.ofRows
private theorem box27919_2_gram88_run0_eq : (box27919_2_gram84_right.bind (run row27919Orientation.signs 6 0x978385419840807354717031)) = box27919_2_gram88_run0 := by decide +kernel

private theorem box27919_2_gram88_run : box27919_2_gram84_right.bind (run row27919Orientation.signs 6 0x978385419840807354717031) = box27919_2_gram88_run0 :=
  box27919_2_gram88_run0_eq

private def box27919_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram88_run0 0 0 3 7 (98503444083134) false).map Grid.toRows)
private def box27919_2_gram88_left : Option (Grid 12) := box27919_2_gram88_leftRows.map Grid.ofRows
private theorem box27919_2_gram88_left_eq : splitChild? row27919Orientation.signs box27919_2_gram88_run0 0 0 3 7 (98503444083134) false = box27919_2_gram88_left := by decide +kernel

private def box27919_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram88_run0 0 0 3 7 (98503444083134) true).map Grid.toRows)
private def box27919_2_gram88_right : Option (Grid 12) := box27919_2_gram88_rightRows.map Grid.ofRows
private theorem box27919_2_gram88_right_eq : splitChild? row27919Orientation.signs box27919_2_gram88_run0 0 0 3 7 (98503444083134) true = box27919_2_gram88_right := by decide +kernel

private def box27919_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram88_left.bind (run row27919Orientation.signs 7 0x2180827332104375807353717031))).map Grid.toRows)
private def box27919_2_gram89_run0 : Option (Grid 12) := box27919_2_gram89_run0Rows.map Grid.ofRows
private theorem box27919_2_gram89_run0_eq : (box27919_2_gram88_left.bind (run row27919Orientation.signs 7 0x2180827332104375807353717031)) = box27919_2_gram89_run0 := by decide +kernel

private theorem box27919_2_gram89_run : box27919_2_gram88_left.bind (run row27919Orientation.signs 7 0x2180827332104375807353717031) = box27919_2_gram89_run0 :=
  box27919_2_gram89_run0_eq

private def box27919_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram89_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27919_2_gram89_left : Option (Grid 12) := box27919_2_gram89_leftRows.map Grid.ofRows
private theorem box27919_2_gram89_left_eq : splitChild? row27919Orientation.signs box27919_2_gram89_run0 0 0 1 7 (-74860611466207) false = box27919_2_gram89_left := by decide +kernel

private def box27919_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram89_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27919_2_gram89_right : Option (Grid 12) := box27919_2_gram89_rightRows.map Grid.ofRows
private theorem box27919_2_gram89_right_eq : splitChild? row27919Orientation.signs box27919_2_gram89_run0 0 0 1 7 (-74860611466207) true = box27919_2_gram89_right := by decide +kernel

private def box27919_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram89_left.bind (run row27919Orientation.signs 10 0x8273321082714031218081738073437132717031))).map Grid.toRows)
private def box27919_2_gram90_run0 : Option (Grid 12) := box27919_2_gram90_run0Rows.map Grid.ofRows
private theorem box27919_2_gram90_run0_eq : (box27919_2_gram89_left.bind (run row27919Orientation.signs 10 0x8273321082714031218081738073437132717031)) = box27919_2_gram90_run0 := by decide +kernel

private theorem box27919_2_gram90_run : box27919_2_gram89_left.bind (run row27919Orientation.signs 10 0x8273321082714031218081738073437132717031) = box27919_2_gram90_run0 :=
  box27919_2_gram90_run0_eq

private def box27919_2_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram90_run0 0 0 1 7 (-80771319620439) false).map Grid.toRows)
private def box27919_2_gram90_left : Option (Grid 12) := box27919_2_gram90_leftRows.map Grid.ofRows
private theorem box27919_2_gram90_left_eq : splitChild? row27919Orientation.signs box27919_2_gram90_run0 0 0 1 7 (-80771319620439) false = box27919_2_gram90_left := by decide +kernel

private def box27919_2_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram90_run0 0 0 1 7 (-80771319620439) true).map Grid.toRows)
private def box27919_2_gram90_right : Option (Grid 12) := box27919_2_gram90_rightRows.map Grid.ofRows
private theorem box27919_2_gram90_right_eq : splitChild? row27919Orientation.signs box27919_2_gram90_run0 0 0 1 7 (-80771319620439) true = box27919_2_gram90_right := by decide +kernel

private def box27919_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram90_left.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180))).map Grid.toRows)
private def box27919_2_gram91_run0 : Option (Grid 12) := box27919_2_gram91_run0Rows.map Grid.ofRows
private theorem box27919_2_gram91_run0_eq : (box27919_2_gram90_left.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180)) = box27919_2_gram91_run0 := by decide +kernel

private theorem box27919_2_gram91_run : box27919_2_gram90_left.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180) = box27919_2_gram91_run0 :=
  box27919_2_gram91_run0_eq

def box27919_2_gram91 : Tree 12 := .close 12 0x208660828062827121806084817380738471827170312180
private theorem box27919_2_gram91_checked : box27919_2_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram91_run (by decide +kernel)

private def box27919_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram90_right.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180))).map Grid.toRows)
private def box27919_2_gram92_run0 : Option (Grid 12) := box27919_2_gram92_run0Rows.map Grid.ofRows
private theorem box27919_2_gram92_run0_eq : (box27919_2_gram90_right.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180)) = box27919_2_gram92_run0 := by decide +kernel

private theorem box27919_2_gram92_run : box27919_2_gram90_right.bind (run row27919Orientation.signs 12 0x208660828062827121806084817380738471827170312180) = box27919_2_gram92_run0 :=
  box27919_2_gram92_run0_eq

def box27919_2_gram92 : Tree 12 := .close 12 0x208660828062827121806084817380738471827170312180
private theorem box27919_2_gram92_checked : box27919_2_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram92_run (by decide +kernel)

def box27919_2_gram90 : Tree 12 := .split 10 0x8273321082714031218081738073437132717031 1 7 (-80771319620439) box27919_2_gram91 box27919_2_gram92
private theorem box27919_2_gram90_checked : box27919_2_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram89_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram90_run box27919_2_gram90_left_eq box27919_2_gram90_right_eq box27919_2_gram91_checked box27919_2_gram92_checked

private def box27919_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram89_right.bind (run row27919Orientation.signs 25 0x70627681618060828062602161828271218061b5b1756184658282712180b785857184718271218081738073607282717031))).map Grid.toRows)
private def box27919_2_gram93_run0 : Option (Grid 12) := box27919_2_gram93_run0Rows.map Grid.ofRows
private theorem box27919_2_gram93_run0_eq : (box27919_2_gram89_right.bind (run row27919Orientation.signs 25 0x70627681618060828062602161828271218061b5b1756184658282712180b785857184718271218081738073607282717031)) = box27919_2_gram93_run0 := by decide +kernel

private theorem box27919_2_gram93_run : box27919_2_gram89_right.bind (run row27919Orientation.signs 25 0x70627681618060828062602161828271218061b5b1756184658282712180b785857184718271218081738073607282717031) = box27919_2_gram93_run0 :=
  box27919_2_gram93_run0_eq

def box27919_2_gram93 : Tree 12 := .close 25 0x70627681618060828062602161828271218061b5b1756184658282712180b785857184718271218081738073607282717031
private theorem box27919_2_gram93_checked : box27919_2_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram93_run (by decide +kernel)

def box27919_2_gram89 : Tree 12 := .split 7 0x2180827332104375807353717031 1 7 (-74860611466207) box27919_2_gram90 box27919_2_gram93
private theorem box27919_2_gram89_checked : box27919_2_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram88_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram89_run box27919_2_gram89_left_eq box27919_2_gram89_right_eq box27919_2_gram90_checked box27919_2_gram93_checked

private def box27919_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram88_right.bind (run row27919Orientation.signs 14 0xb397b78321303210b397b7532130b398b39797839873b75397533271))).map Grid.toRows)
private def box27919_2_gram94_run0 : Option (Grid 12) := box27919_2_gram94_run0Rows.map Grid.ofRows
private theorem box27919_2_gram94_run0_eq : (box27919_2_gram88_right.bind (run row27919Orientation.signs 14 0xb397b78321303210b397b7532130b398b39797839873b75397533271)) = box27919_2_gram94_run0 := by decide +kernel

private theorem box27919_2_gram94_run : box27919_2_gram88_right.bind (run row27919Orientation.signs 14 0xb397b78321303210b397b7532130b398b39797839873b75397533271) = box27919_2_gram94_run0 :=
  box27919_2_gram94_run0_eq

private def box27919_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram94_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27919_2_gram94_left : Option (Grid 12) := box27919_2_gram94_leftRows.map Grid.ofRows
private theorem box27919_2_gram94_left_eq : splitChild? row27919Orientation.signs box27919_2_gram94_run0 0 0 1 7 (-74860611466207) false = box27919_2_gram94_left := by decide +kernel

private def box27919_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram94_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27919_2_gram94_right : Option (Grid 12) := box27919_2_gram94_rightRows.map Grid.ofRows
private theorem box27919_2_gram94_right_eq : splitChild? row27919Orientation.signs box27919_2_gram94_run0 0 0 1 7 (-74860611466207) true = box27919_2_gram94_right := by decide +kernel

private def box27919_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram94_left.bind (run row27919Orientation.signs 21 0x21b6617361826152b28121306320b1756084b75365824081857184718273817380738271327170313210))).map Grid.toRows)
private def box27919_2_gram95_run0 : Option (Grid 12) := box27919_2_gram95_run0Rows.map Grid.ofRows
private theorem box27919_2_gram95_run0_eq : (box27919_2_gram94_left.bind (run row27919Orientation.signs 21 0x21b6617361826152b28121306320b1756084b75365824081857184718273817380738271327170313210)) = box27919_2_gram95_run0 := by decide +kernel

private theorem box27919_2_gram95_run : box27919_2_gram94_left.bind (run row27919Orientation.signs 21 0x21b6617361826152b28121306320b1756084b75365824081857184718273817380738271327170313210) = box27919_2_gram95_run0 :=
  box27919_2_gram95_run0_eq

def box27919_2_gram95 : Tree 12 := .close 21 0x21b6617361826152b28121306320b1756084b75365824081857184718273817380738271327170313210
private theorem box27919_2_gram95_checked : box27919_2_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram95_run (by decide +kernel)

private def box27919_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram94_right.bind (run row27919Orientation.signs 31 0x321021b6b1756184b7536182b281827164802180b39761b5b175b7536582b7814081847182712180b397b785b1758573827381738073b753537170313210))).map Grid.toRows)
private def box27919_2_gram96_run0 : Option (Grid 12) := box27919_2_gram96_run0Rows.map Grid.ofRows
private theorem box27919_2_gram96_run0_eq : (box27919_2_gram94_right.bind (run row27919Orientation.signs 31 0x321021b6b1756184b7536182b281827164802180b39761b5b175b7536582b7814081847182712180b397b785b1758573827381738073b753537170313210)) = box27919_2_gram96_run0 := by decide +kernel

private theorem box27919_2_gram96_run : box27919_2_gram94_right.bind (run row27919Orientation.signs 31 0x321021b6b1756184b7536182b281827164802180b39761b5b175b7536582b7814081847182712180b397b785b1758573827381738073b753537170313210) = box27919_2_gram96_run0 :=
  box27919_2_gram96_run0_eq

def box27919_2_gram96 : Tree 12 := .close 31 0x321021b6b1756184b7536182b281827164802180b39761b5b175b7536582b7814081847182712180b397b785b1758573827381738073b753537170313210
private theorem box27919_2_gram96_checked : box27919_2_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram96_run (by decide +kernel)

def box27919_2_gram94 : Tree 12 := .split 14 0xb397b78321303210b397b7532130b398b39797839873b75397533271 1 7 (-74860611466207) box27919_2_gram95 box27919_2_gram96
private theorem box27919_2_gram94_checked : box27919_2_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram88_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram94_run box27919_2_gram94_left_eq box27919_2_gram94_right_eq box27919_2_gram95_checked box27919_2_gram96_checked

def box27919_2_gram88 : Tree 12 := .split 6 0x978385419840807354717031 3 7 (98503444083134) box27919_2_gram89 box27919_2_gram94
private theorem box27919_2_gram88_checked : box27919_2_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram84_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram88_run box27919_2_gram88_left_eq box27919_2_gram88_right_eq box27919_2_gram89_checked box27919_2_gram94_checked

def box27919_2_gram84 : Tree 12 := .split 1 0x2130 1 7 (-86682027774671) box27919_2_gram85 box27919_2_gram88
private theorem box27919_2_gram84_checked : box27919_2_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram84_run box27919_2_gram84_left_eq box27919_2_gram84_right_eq box27919_2_gram85_checked box27919_2_gram88_checked

def box27919_2_gram62 : Tree 12 := .split 0 0x0 3 7 (86682027774670) box27919_2_gram63 box27919_2_gram84
theorem box27919_2_gram62_checked : box27919_2_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram62_run box27919_2_gram62_left_eq box27919_2_gram62_right_eq box27919_2_gram63_checked box27919_2_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

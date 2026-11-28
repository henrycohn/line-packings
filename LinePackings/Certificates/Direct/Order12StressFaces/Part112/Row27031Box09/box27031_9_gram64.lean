module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_9_gram64_run0 : Option (Grid 12) := box27031_9_gram64_run0Rows.map Grid.ofRows
private theorem box27031_9_gram64_run0_eq : (box27031_9_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_9_gram64_run0 := by decide +kernel

private theorem box27031_9_gram64_run : box27031_9_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_9_gram64_run0 :=
  box27031_9_gram64_run0_eq

private def box27031_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram64_run0 0 0 4 7 (-115399824534878) false).map Grid.toRows)
private def box27031_9_gram64_left : Option (Grid 12) := box27031_9_gram64_leftRows.map Grid.ofRows
private theorem box27031_9_gram64_left_eq : splitChild? row27031Orientation.signs box27031_9_gram64_run0 0 0 4 7 (-115399824534878) false = box27031_9_gram64_left := by decide +kernel

private def box27031_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram64_run0 0 0 4 7 (-115399824534878) true).map Grid.toRows)
private def box27031_9_gram64_right : Option (Grid 12) := box27031_9_gram64_rightRows.map Grid.ofRows
private theorem box27031_9_gram64_right_eq : splitChild? row27031Orientation.signs box27031_9_gram64_run0 0 0 4 7 (-115399824534878) true = box27031_9_gram64_right := by decide +kernel

private def box27031_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram64_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_9_gram65_run0 : Option (Grid 12) := box27031_9_gram65_run0Rows.map Grid.ofRows
private theorem box27031_9_gram65_run0_eq : (box27031_9_gram64_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_9_gram65_run0 := by decide +kernel

private theorem box27031_9_gram65_run : box27031_9_gram64_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_9_gram65_run0 :=
  box27031_9_gram65_run0_eq

private def box27031_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram65_run0 0 0 0 10 (-160487578222320) false).map Grid.toRows)
private def box27031_9_gram65_left : Option (Grid 12) := box27031_9_gram65_leftRows.map Grid.ofRows
private theorem box27031_9_gram65_left_eq : splitChild? row27031Orientation.signs box27031_9_gram65_run0 0 0 0 10 (-160487578222320) false = box27031_9_gram65_left := by decide +kernel

private def box27031_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram65_run0 0 0 0 10 (-160487578222320) true).map Grid.toRows)
private def box27031_9_gram65_right : Option (Grid 12) := box27031_9_gram65_rightRows.map Grid.ofRows
private theorem box27031_9_gram65_right_eq : splitChild? row27031Orientation.signs box27031_9_gram65_run0 0 0 0 10 (-160487578222320) true = box27031_9_gram65_right := by decide +kernel

private def box27031_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram65_left.bind (run row27031Orientation.signs 11 0x42303250a23052a150a1a341a230a130a320a410a310))).map Grid.toRows)
private def box27031_9_gram66_run0 : Option (Grid 12) := box27031_9_gram66_run0Rows.map Grid.ofRows
private theorem box27031_9_gram66_run0_eq : (box27031_9_gram65_left.bind (run row27031Orientation.signs 11 0x42303250a23052a150a1a341a230a130a320a410a310)) = box27031_9_gram66_run0 := by decide +kernel

private theorem box27031_9_gram66_run : box27031_9_gram65_left.bind (run row27031Orientation.signs 11 0x42303250a23052a150a1a341a230a130a320a410a310) = box27031_9_gram66_run0 :=
  box27031_9_gram66_run0_eq

private def box27031_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram66_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box27031_9_gram66_left : Option (Grid 12) := box27031_9_gram66_leftRows.map Grid.ofRows
private theorem box27031_9_gram66_left_eq : splitChild? row27031Orientation.signs box27031_9_gram66_run0 0 0 0 7 (161441033371359) false = box27031_9_gram66_left := by decide +kernel

private def box27031_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram66_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box27031_9_gram66_right : Option (Grid 12) := box27031_9_gram66_rightRows.map Grid.ofRows
private theorem box27031_9_gram66_right_eq : splitChild? row27031Orientation.signs box27031_9_gram66_run0 0 0 0 7 (161441033371359) true = box27031_9_gram66_right := by decide +kernel

private def box27031_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram66_left.bind (run row27031Orientation.signs 12 0x32505210213032502150521050a1a431a1302130a320a270))).map Grid.toRows)
private def box27031_9_gram67_run0 : Option (Grid 12) := box27031_9_gram67_run0Rows.map Grid.ofRows
private theorem box27031_9_gram67_run0_eq : (box27031_9_gram66_left.bind (run row27031Orientation.signs 12 0x32505210213032502150521050a1a431a1302130a320a270)) = box27031_9_gram67_run0 := by decide +kernel

private theorem box27031_9_gram67_run : box27031_9_gram66_left.bind (run row27031Orientation.signs 12 0x32505210213032502150521050a1a431a1302130a320a270) = box27031_9_gram67_run0 :=
  box27031_9_gram67_run0_eq

private def box27031_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram67_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram67_left : Option (Grid 12) := box27031_9_gram67_leftRows.map Grid.ofRows
private theorem box27031_9_gram67_left_eq : splitChild? row27031Orientation.signs box27031_9_gram67_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram67_left := by decide +kernel

private def box27031_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram67_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram67_right : Option (Grid 12) := box27031_9_gram67_rightRows.map Grid.ofRows
private theorem box27031_9_gram67_right_eq : splitChild? row27031Orientation.signs box27031_9_gram67_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram67_right := by decide +kernel

private def box27031_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram67_left.bind (run row27031Orientation.signs 4 0x9174719471402130))).map Grid.toRows)
private def box27031_9_gram68_run0 : Option (Grid 12) := box27031_9_gram68_run0Rows.map Grid.ofRows
private theorem box27031_9_gram68_run0_eq : (box27031_9_gram67_left.bind (run row27031Orientation.signs 4 0x9174719471402130)) = box27031_9_gram68_run0 := by decide +kernel

private theorem box27031_9_gram68_run : box27031_9_gram67_left.bind (run row27031Orientation.signs 4 0x9174719471402130) = box27031_9_gram68_run0 :=
  box27031_9_gram68_run0_eq

private def box27031_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram68_run0 0 0 0 10 (-183984910215081) false).map Grid.toRows)
private def box27031_9_gram68_left : Option (Grid 12) := box27031_9_gram68_leftRows.map Grid.ofRows
private theorem box27031_9_gram68_left_eq : splitChild? row27031Orientation.signs box27031_9_gram68_run0 0 0 0 10 (-183984910215081) false = box27031_9_gram68_left := by decide +kernel

private def box27031_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram68_run0 0 0 0 10 (-183984910215081) true).map Grid.toRows)
private def box27031_9_gram68_right : Option (Grid 12) := box27031_9_gram68_rightRows.map Grid.ofRows
private theorem box27031_9_gram68_right_eq : splitChild? row27031Orientation.signs box27031_9_gram68_run0 0 0 0 10 (-183984910215081) true = box27031_9_gram68_right := by decide +kernel

private def box27031_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram68_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_9_gram69_run0 : Option (Grid 12) := box27031_9_gram69_run0Rows.map Grid.ofRows
private theorem box27031_9_gram69_run0_eq : (box27031_9_gram68_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_9_gram69_run0 := by decide +kernel

private theorem box27031_9_gram69_run : box27031_9_gram68_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_9_gram69_run0 :=
  box27031_9_gram69_run0_eq

def box27031_9_gram69 : Tree 12 := .close 1 0xa210
private theorem box27031_9_gram69_checked : box27031_9_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram69_run (by decide +kernel)

private def box27031_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram68_right.bind (run row27031Orientation.signs 32 0x905390439372907292a1a971a9419541934173a02150324092a791a795a491a4a27350a1a971a941a341a431423173a021503240a1302130a320541042a750a14231a2703250a230a130a410a3105210))).map Grid.toRows)
private def box27031_9_gram70_run0 : Option (Grid 12) := box27031_9_gram70_run0Rows.map Grid.ofRows
private theorem box27031_9_gram70_run0_eq : (box27031_9_gram68_right.bind (run row27031Orientation.signs 32 0x905390439372907292a1a971a9419541934173a02150324092a791a795a491a4a27350a1a971a941a341a431423173a021503240a1302130a320541042a750a14231a2703250a230a130a410a3105210)) = box27031_9_gram70_run0 := by decide +kernel

private def box27031_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram70_run0.bind (run row27031Orientation.signs 8 0x905390439372907292a1a971a9419541))).map Grid.toRows)
private def box27031_9_gram70_run32 : Option (Grid 12) := box27031_9_gram70_run32Rows.map Grid.ofRows
private theorem box27031_9_gram70_run32_eq : (box27031_9_gram70_run0.bind (run row27031Orientation.signs 8 0x905390439372907292a1a971a9419541)) = box27031_9_gram70_run32 := by decide +kernel

private theorem box27031_9_gram70_run : box27031_9_gram68_right.bind (run row27031Orientation.signs 40 0x905390439372907292a1a971a9419541934173a02150324092a791a795a491a4a27350a1a971a941a341a431423173a021503240a1302130a320541042a750a14231a2703250a230a130a410a3105210) = box27031_9_gram70_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x905390439372907292a1a971a9419541934173a02150324092a791a795a491a4a27350a1a971a941a341a431423173a021503240a1302130a320541042a750a14231a2703250a230a130a410a3105210 box27031_9_gram70_run0_eq (box27031_9_gram70_run32_eq)

def box27031_9_gram70 : Tree 12 := .close 40 0x905390439372907292a1a971a9419541934173a02150324092a791a795a491a4a27350a1a971a941a341a431423173a021503240a1302130a320541042a750a14231a2703250a230a130a410a3105210
private theorem box27031_9_gram70_checked : box27031_9_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram70_run (by decide +kernel)

def box27031_9_gram68 : Tree 12 := .split 4 0x9174719471402130 0 10 (-183984910215081) box27031_9_gram69 box27031_9_gram70
private theorem box27031_9_gram68_checked : box27031_9_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram68_run box27031_9_gram68_left_eq box27031_9_gram68_right_eq box27031_9_gram69_checked box27031_9_gram70_checked

private def box27031_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram67_right.bind (run row27031Orientation.signs 5 0x4321214042a742312130))).map Grid.toRows)
private def box27031_9_gram71_run0 : Option (Grid 12) := box27031_9_gram71_run0Rows.map Grid.ofRows
private theorem box27031_9_gram71_run0_eq : (box27031_9_gram67_right.bind (run row27031Orientation.signs 5 0x4321214042a742312130)) = box27031_9_gram71_run0 := by decide +kernel

private theorem box27031_9_gram71_run : box27031_9_gram67_right.bind (run row27031Orientation.signs 5 0x4321214042a742312130) = box27031_9_gram71_run0 :=
  box27031_9_gram71_run0_eq

def box27031_9_gram71 : Tree 12 := .close 5 0x4321214042a742312130
private theorem box27031_9_gram71_checked : box27031_9_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram67_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram71_run (by decide +kernel)

def box27031_9_gram67 : Tree 12 := .split 12 0x32505210213032502150521050a1a431a1302130a320a270 4 7 (-161441033371360) box27031_9_gram68 box27031_9_gram71
private theorem box27031_9_gram67_checked : box27031_9_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram67_run box27031_9_gram67_left_eq box27031_9_gram67_right_eq box27031_9_gram68_checked box27031_9_gram71_checked

private def box27031_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram66_right.bind (run row27031Orientation.signs 3 0x10a5a072a270))).map Grid.toRows)
private def box27031_9_gram72_run0 : Option (Grid 12) := box27031_9_gram72_run0Rows.map Grid.ofRows
private theorem box27031_9_gram72_run0_eq : (box27031_9_gram66_right.bind (run row27031Orientation.signs 3 0x10a5a072a270)) = box27031_9_gram72_run0 := by decide +kernel

private theorem box27031_9_gram72_run : box27031_9_gram66_right.bind (run row27031Orientation.signs 3 0x10a5a072a270) = box27031_9_gram72_run0 :=
  box27031_9_gram72_run0_eq

def box27031_9_gram72 : Tree 12 := .close 3 0x10a5a072a270
private theorem box27031_9_gram72_checked : box27031_9_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram72_run (by decide +kernel)

def box27031_9_gram66 : Tree 12 := .split 11 0x42303250a23052a150a1a341a230a130a320a410a310 0 7 (161441033371359) box27031_9_gram67 box27031_9_gram72
private theorem box27031_9_gram66_checked : box27031_9_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram66_run box27031_9_gram66_left_eq box27031_9_gram66_right_eq box27031_9_gram67_checked box27031_9_gram72_checked

private theorem box27031_9_gram73_run : box27031_9_gram65_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram65_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram65_right

private def box27031_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram65_right 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box27031_9_gram73_left : Option (Grid 12) := box27031_9_gram73_leftRows.map Grid.ofRows
private theorem box27031_9_gram73_left_eq : splitChild? row27031Orientation.signs box27031_9_gram65_right 0 0 0 7 (161441033371359) false = box27031_9_gram73_left := by decide +kernel

private def box27031_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram65_right 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box27031_9_gram73_right : Option (Grid 12) := box27031_9_gram73_rightRows.map Grid.ofRows
private theorem box27031_9_gram73_right_eq : splitChild? row27031Orientation.signs box27031_9_gram65_right 0 0 0 7 (161441033371359) true = box27031_9_gram73_right := by decide +kernel

private theorem box27031_9_gram74_run : box27031_9_gram73_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram73_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram73_left

private def box27031_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram73_left 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram74_left : Option (Grid 12) := box27031_9_gram74_leftRows.map Grid.ofRows
private theorem box27031_9_gram74_left_eq : splitChild? row27031Orientation.signs box27031_9_gram73_left 0 0 4 7 (-161441033371360) false = box27031_9_gram74_left := by decide +kernel

private def box27031_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram73_left 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram74_right : Option (Grid 12) := box27031_9_gram74_rightRows.map Grid.ofRows
private theorem box27031_9_gram74_right_eq : splitChild? row27031Orientation.signs box27031_9_gram73_left 0 0 4 7 (-161441033371360) true = box27031_9_gram74_right := by decide +kernel

private def box27031_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram74_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_9_gram75_run0 : Option (Grid 12) := box27031_9_gram75_run0Rows.map Grid.ofRows
private theorem box27031_9_gram75_run0_eq : (box27031_9_gram74_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_9_gram75_run0 := by decide +kernel

private theorem box27031_9_gram75_run : box27031_9_gram74_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_9_gram75_run0 :=
  box27031_9_gram75_run0_eq

private def box27031_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram75_run0 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram75_left : Option (Grid 12) := box27031_9_gram75_leftRows.map Grid.ofRows
private theorem box27031_9_gram75_left_eq : splitChild? row27031Orientation.signs box27031_9_gram75_run0 0 0 0 10 (-136990246229560) false = box27031_9_gram75_left := by decide +kernel

private def box27031_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram75_run0 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram75_right : Option (Grid 12) := box27031_9_gram75_rightRows.map Grid.ofRows
private theorem box27031_9_gram75_right_eq : splitChild? row27031Orientation.signs box27031_9_gram75_run0 0 0 0 10 (-136990246229560) true = box27031_9_gram75_right := by decide +kernel

private def box27031_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram75_left.bind (run row27031Orientation.signs 1 0xa310))).map Grid.toRows)
private def box27031_9_gram76_run0 : Option (Grid 12) := box27031_9_gram76_run0Rows.map Grid.ofRows
private theorem box27031_9_gram76_run0_eq : (box27031_9_gram75_left.bind (run row27031Orientation.signs 1 0xa310)) = box27031_9_gram76_run0 := by decide +kernel

private theorem box27031_9_gram76_run : box27031_9_gram75_left.bind (run row27031Orientation.signs 1 0xa310) = box27031_9_gram76_run0 :=
  box27031_9_gram76_run0_eq

private def box27031_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram76_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27031_9_gram76_left : Option (Grid 12) := box27031_9_gram76_leftRows.map Grid.ofRows
private theorem box27031_9_gram76_left_eq : splitChild? row27031Orientation.signs box27031_9_gram76_run0 0 0 0 7 (138420428953118) false = box27031_9_gram76_left := by decide +kernel

private def box27031_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram76_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27031_9_gram76_right : Option (Grid 12) := box27031_9_gram76_rightRows.map Grid.ofRows
private theorem box27031_9_gram76_right_eq : splitChild? row27031Orientation.signs box27031_9_gram76_run0 0 0 0 7 (138420428953118) true = box27031_9_gram76_right := by decide +kernel

private def box27031_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram76_left.bind (run row27031Orientation.signs 29 0x2140213042313240213042104297214392a1a97132402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_9_gram77_run0 : Option (Grid 12) := box27031_9_gram77_run0Rows.map Grid.ofRows
private theorem box27031_9_gram77_run0_eq : (box27031_9_gram76_left.bind (run row27031Orientation.signs 29 0x2140213042313240213042104297214392a1a97132402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140)) = box27031_9_gram77_run0 := by decide +kernel

private theorem box27031_9_gram77_run : box27031_9_gram76_left.bind (run row27031Orientation.signs 29 0x2140213042313240213042104297214392a1a97132402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140) = box27031_9_gram77_run0 :=
  box27031_9_gram77_run0_eq

def box27031_9_gram77 : Tree 12 := .close 29 0x2140213042313240213042104297214392a1a97132402130429791a492a1a971423132a021a0a430a1302130a3204297917432a0a370a2707140
private theorem box27031_9_gram77_checked : box27031_9_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram77_run (by decide +kernel)

private def box27031_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram76_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_9_gram78_run0 : Option (Grid 12) := box27031_9_gram78_run0Rows.map Grid.ofRows
private theorem box27031_9_gram78_run0_eq : (box27031_9_gram76_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320)) = box27031_9_gram78_run0 := by decide +kernel

private theorem box27031_9_gram78_run : box27031_9_gram76_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320) = box27031_9_gram78_run0 :=
  box27031_9_gram78_run0_eq

def box27031_9_gram78 : Tree 12 := .close 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320
private theorem box27031_9_gram78_checked : box27031_9_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram78_run (by decide +kernel)

def box27031_9_gram76 : Tree 12 := .split 1 0xa310 0 7 (138420428953118) box27031_9_gram77 box27031_9_gram78
private theorem box27031_9_gram76_checked : box27031_9_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram76_run box27031_9_gram76_left_eq box27031_9_gram76_right_eq box27031_9_gram77_checked box27031_9_gram78_checked

private def box27031_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram75_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_9_gram79_run0 : Option (Grid 12) := box27031_9_gram79_run0Rows.map Grid.ofRows
private theorem box27031_9_gram79_run0_eq : (box27031_9_gram75_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_9_gram79_run0 := by decide +kernel

private theorem box27031_9_gram79_run : box27031_9_gram75_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_9_gram79_run0 :=
  box27031_9_gram79_run0_eq

private def box27031_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram79_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27031_9_gram79_left : Option (Grid 12) := box27031_9_gram79_leftRows.map Grid.ofRows
private theorem box27031_9_gram79_left_eq : splitChild? row27031Orientation.signs box27031_9_gram79_run0 0 0 0 7 (138420428953118) false = box27031_9_gram79_left := by decide +kernel

private def box27031_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram79_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27031_9_gram79_right : Option (Grid 12) := box27031_9_gram79_rightRows.map Grid.ofRows
private theorem box27031_9_gram79_right_eq : splitChild? row27031Orientation.signs box27031_9_gram79_run0 0 0 0 7 (138420428953118) true = box27031_9_gram79_right := by decide +kernel

private def box27031_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram79_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_9_gram80_run0 : Option (Grid 12) := box27031_9_gram80_run0Rows.map Grid.ofRows
private theorem box27031_9_gram80_run0_eq : (box27031_9_gram79_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140)) = box27031_9_gram80_run0 := by decide +kernel

private theorem box27031_9_gram80_run : box27031_9_gram79_left.bind (run row27031Orientation.signs 12 0x429792a1423121304297a97132a0a130a3209174a2707140) = box27031_9_gram80_run0 :=
  box27031_9_gram80_run0_eq

private def box27031_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram80_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram80_left : Option (Grid 12) := box27031_9_gram80_leftRows.map Grid.ofRows
private theorem box27031_9_gram80_left_eq : splitChild? row27031Orientation.signs box27031_9_gram80_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram80_left := by decide +kernel

private def box27031_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram80_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram80_right : Option (Grid 12) := box27031_9_gram80_rightRows.map Grid.ofRows
private theorem box27031_9_gram80_right_eq : splitChild? row27031Orientation.signs box27031_9_gram80_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram80_right := by decide +kernel

private def box27031_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram80_left.bind (run row27031Orientation.signs 16 0x2140213042104297214392a1a97132a0a340a49742977194917492a1a9717140))).map Grid.toRows)
private def box27031_9_gram81_run0 : Option (Grid 12) := box27031_9_gram81_run0Rows.map Grid.ofRows
private theorem box27031_9_gram81_run0_eq : (box27031_9_gram80_left.bind (run row27031Orientation.signs 16 0x2140213042104297214392a1a97132a0a340a49742977194917492a1a9717140)) = box27031_9_gram81_run0 := by decide +kernel

private theorem box27031_9_gram81_run : box27031_9_gram80_left.bind (run row27031Orientation.signs 16 0x2140213042104297214392a1a97132a0a340a49742977194917492a1a9717140) = box27031_9_gram81_run0 :=
  box27031_9_gram81_run0_eq

def box27031_9_gram81 : Tree 12 := .close 16 0x2140213042104297214392a1a97132a0a340a49742977194917492a1a9717140
private theorem box27031_9_gram81_checked : box27031_9_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram81_run (by decide +kernel)

private def box27031_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram80_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140))).map Grid.toRows)
private def box27031_9_gram82_run0 : Option (Grid 12) := box27031_9_gram82_run0Rows.map Grid.ofRows
private theorem box27031_9_gram82_run0_eq : (box27031_9_gram80_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140)) = box27031_9_gram82_run0 := by decide +kernel

private theorem box27031_9_gram82_run : box27031_9_gram80_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140) = box27031_9_gram82_run0 :=
  box27031_9_gram82_run0_eq

def box27031_9_gram82 : Tree 12 := .close 5 0x429792a4a47142707140
private theorem box27031_9_gram82_checked : box27031_9_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram82_run (by decide +kernel)

def box27031_9_gram80 : Tree 12 := .split 12 0x429792a1423121304297a97132a0a130a3209174a2707140 4 7 (-184461637789601) box27031_9_gram81 box27031_9_gram82
private theorem box27031_9_gram80_checked : box27031_9_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram80_run box27031_9_gram80_left_eq box27031_9_gram80_right_eq box27031_9_gram81_checked box27031_9_gram82_checked

private def box27031_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram79_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a1429791a492a1a971423132a0a430a1302130a3204297917432a0a370a27071407320))).map Grid.toRows)
private def box27031_9_gram83_run0 : Option (Grid 12) := box27031_9_gram83_run0Rows.map Grid.ofRows
private theorem box27031_9_gram83_run0_eq : (box27031_9_gram79_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a1429791a492a1a971423132a0a430a1302130a3204297917432a0a370a27071407320)) = box27031_9_gram83_run0 := by decide +kernel

private theorem box27031_9_gram83_run : box27031_9_gram79_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a1429791a492a1a971423132a0a430a1302130a3204297917432a0a370a27071407320) = box27031_9_gram83_run0 :=
  box27031_9_gram83_run0_eq

def box27031_9_gram83 : Tree 12 := .close 23 0x2140213032104297214392a1429791a492a1a971423132a0a430a1302130a3204297917432a0a370a27071407320
private theorem box27031_9_gram83_checked : box27031_9_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram83_run (by decide +kernel)

def box27031_9_gram79 : Tree 12 := .split 1 0xa340 0 7 (138420428953118) box27031_9_gram80 box27031_9_gram83
private theorem box27031_9_gram79_checked : box27031_9_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram79_run box27031_9_gram79_left_eq box27031_9_gram79_right_eq box27031_9_gram80_checked box27031_9_gram83_checked

def box27031_9_gram75 : Tree 12 := .split 2 0xa4977194 0 10 (-136990246229560) box27031_9_gram76 box27031_9_gram79
private theorem box27031_9_gram75_checked : box27031_9_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram75_run box27031_9_gram75_left_eq box27031_9_gram75_right_eq box27031_9_gram76_checked box27031_9_gram79_checked

private theorem box27031_9_gram84_run : box27031_9_gram74_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram74_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram74_right

private def box27031_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram74_right 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram84_left : Option (Grid 12) := box27031_9_gram84_leftRows.map Grid.ofRows
private theorem box27031_9_gram84_left_eq : splitChild? row27031Orientation.signs box27031_9_gram74_right 0 0 0 10 (-136990246229560) false = box27031_9_gram84_left := by decide +kernel

private def box27031_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram74_right 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram84_right : Option (Grid 12) := box27031_9_gram84_rightRows.map Grid.ofRows
private theorem box27031_9_gram84_right_eq : splitChild? row27031Orientation.signs box27031_9_gram74_right 0 0 0 10 (-136990246229560) true = box27031_9_gram84_right := by decide +kernel

private def box27031_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram84_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310))).map Grid.toRows)
private def box27031_9_gram85_run0 : Option (Grid 12) := box27031_9_gram85_run0Rows.map Grid.ofRows
private theorem box27031_9_gram85_run0_eq : (box27031_9_gram84_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310)) = box27031_9_gram85_run0 := by decide +kernel

private theorem box27031_9_gram85_run : box27031_9_gram84_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310) = box27031_9_gram85_run0 :=
  box27031_9_gram85_run0_eq

private def box27031_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram85_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27031_9_gram85_left : Option (Grid 12) := box27031_9_gram85_leftRows.map Grid.ofRows
private theorem box27031_9_gram85_left_eq : splitChild? row27031Orientation.signs box27031_9_gram85_run0 0 0 0 7 (138420428953118) false = box27031_9_gram85_left := by decide +kernel

private def box27031_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram85_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27031_9_gram85_right : Option (Grid 12) := box27031_9_gram85_rightRows.map Grid.ofRows
private theorem box27031_9_gram85_right_eq : splitChild? row27031Orientation.signs box27031_9_gram85_run0 0 0 0 7 (138420428953118) true = box27031_9_gram85_right := by decide +kernel

private def box27031_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram85_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_9_gram86_run0 : Option (Grid 12) := box27031_9_gram86_run0Rows.map Grid.ofRows
private theorem box27031_9_gram86_run0_eq : (box27031_9_gram85_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_9_gram86_run0 := by decide +kernel

private theorem box27031_9_gram86_run : box27031_9_gram85_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_9_gram86_run0 :=
  box27031_9_gram86_run0_eq

def box27031_9_gram86 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_9_gram86_checked : box27031_9_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram86_run (by decide +kernel)

private def box27031_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram85_right.bind (run row27031Orientation.signs 10 0x7420429792a1a9719174a2704270714071307320))).map Grid.toRows)
private def box27031_9_gram87_run0 : Option (Grid 12) := box27031_9_gram87_run0Rows.map Grid.ofRows
private theorem box27031_9_gram87_run0_eq : (box27031_9_gram85_right.bind (run row27031Orientation.signs 10 0x7420429792a1a9719174a2704270714071307320)) = box27031_9_gram87_run0 := by decide +kernel

private theorem box27031_9_gram87_run : box27031_9_gram85_right.bind (run row27031Orientation.signs 10 0x7420429792a1a9719174a2704270714071307320) = box27031_9_gram87_run0 :=
  box27031_9_gram87_run0_eq

def box27031_9_gram87 : Tree 12 := .close 10 0x7420429792a1a9719174a2704270714071307320
private theorem box27031_9_gram87_checked : box27031_9_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram87_run (by decide +kernel)

def box27031_9_gram85 : Tree 12 := .split 12 0x4231213073a032a04230a130a32032a0a270a230a410a310 0 7 (138420428953118) box27031_9_gram86 box27031_9_gram87
private theorem box27031_9_gram85_checked : box27031_9_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram85_run box27031_9_gram85_left_eq box27031_9_gram85_right_eq box27031_9_gram86_checked box27031_9_gram87_checked

private def box27031_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram84_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310))).map Grid.toRows)
private def box27031_9_gram88_run0 : Option (Grid 12) := box27031_9_gram88_run0Rows.map Grid.ofRows
private theorem box27031_9_gram88_run0_eq : (box27031_9_gram84_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310)) = box27031_9_gram88_run0 := by decide +kernel

private theorem box27031_9_gram88_run : box27031_9_gram84_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310) = box27031_9_gram88_run0 :=
  box27031_9_gram88_run0_eq

private def box27031_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram88_run0 0 0 0 7 (138420428953118) false).map Grid.toRows)
private def box27031_9_gram88_left : Option (Grid 12) := box27031_9_gram88_leftRows.map Grid.ofRows
private theorem box27031_9_gram88_left_eq : splitChild? row27031Orientation.signs box27031_9_gram88_run0 0 0 0 7 (138420428953118) false = box27031_9_gram88_left := by decide +kernel

private def box27031_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram88_run0 0 0 0 7 (138420428953118) true).map Grid.toRows)
private def box27031_9_gram88_right : Option (Grid 12) := box27031_9_gram88_rightRows.map Grid.ofRows
private theorem box27031_9_gram88_right_eq : splitChild? row27031Orientation.signs box27031_9_gram88_run0 0 0 0 7 (138420428953118) true = box27031_9_gram88_right := by decide +kernel

private def box27031_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram88_left.bind (run row27031Orientation.signs 3 0x713073a0a270))).map Grid.toRows)
private def box27031_9_gram89_run0 : Option (Grid 12) := box27031_9_gram89_run0Rows.map Grid.ofRows
private theorem box27031_9_gram89_run0_eq : (box27031_9_gram88_left.bind (run row27031Orientation.signs 3 0x713073a0a270)) = box27031_9_gram89_run0 := by decide +kernel

private theorem box27031_9_gram89_run : box27031_9_gram88_left.bind (run row27031Orientation.signs 3 0x713073a0a270) = box27031_9_gram89_run0 :=
  box27031_9_gram89_run0_eq

private def box27031_9_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram89_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram89_left : Option (Grid 12) := box27031_9_gram89_leftRows.map Grid.ofRows
private theorem box27031_9_gram89_left_eq : splitChild? row27031Orientation.signs box27031_9_gram89_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram89_left := by decide +kernel

private def box27031_9_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram89_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram89_right : Option (Grid 12) := box27031_9_gram89_rightRows.map Grid.ofRows
private theorem box27031_9_gram89_right_eq : splitChild? row27031Orientation.signs box27031_9_gram89_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram89_right := by decide +kernel

private def box27031_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram89_left.bind (run row27031Orientation.signs 18 0x209492749074907292a1a97142a0a47071402140a430a13071309174a370427073407140))).map Grid.toRows)
private def box27031_9_gram90_run0 : Option (Grid 12) := box27031_9_gram90_run0Rows.map Grid.ofRows
private theorem box27031_9_gram90_run0_eq : (box27031_9_gram89_left.bind (run row27031Orientation.signs 18 0x209492749074907292a1a97142a0a47071402140a430a13071309174a370427073407140)) = box27031_9_gram90_run0 := by decide +kernel

private theorem box27031_9_gram90_run : box27031_9_gram89_left.bind (run row27031Orientation.signs 18 0x209492749074907292a1a97142a0a47071402140a430a13071309174a370427073407140) = box27031_9_gram90_run0 :=
  box27031_9_gram90_run0_eq

def box27031_9_gram90 : Tree 12 := .close 18 0x209492749074907292a1a97142a0a47071402140a430a13071309174a370427073407140
private theorem box27031_9_gram90_checked : box27031_9_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram89_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram90_run (by decide +kernel)

private def box27031_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram89_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_9_gram91_run0 : Option (Grid 12) := box27031_9_gram91_run0Rows.map Grid.ofRows
private theorem box27031_9_gram91_run0_eq : (box27031_9_gram89_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_9_gram91_run0 := by decide +kernel

private theorem box27031_9_gram91_run : box27031_9_gram89_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_9_gram91_run0 :=
  box27031_9_gram91_run0_eq

def box27031_9_gram91 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_9_gram91_checked : box27031_9_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram89_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram91_run (by decide +kernel)

def box27031_9_gram89 : Tree 12 := .split 3 0x713073a0a270 4 7 (-138420428953119) box27031_9_gram90 box27031_9_gram91
private theorem box27031_9_gram89_checked : box27031_9_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram88_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram89_run box27031_9_gram89_left_eq box27031_9_gram89_right_eq box27031_9_gram90_checked box27031_9_gram91_checked

private def box27031_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram88_right.bind (run row27031Orientation.signs 8 0x9174a430a1307130a320a27073407320))).map Grid.toRows)
private def box27031_9_gram92_run0 : Option (Grid 12) := box27031_9_gram92_run0Rows.map Grid.ofRows
private theorem box27031_9_gram92_run0_eq : (box27031_9_gram88_right.bind (run row27031Orientation.signs 8 0x9174a430a1307130a320a27073407320)) = box27031_9_gram92_run0 := by decide +kernel

private theorem box27031_9_gram92_run : box27031_9_gram88_right.bind (run row27031Orientation.signs 8 0x9174a430a1307130a320a27073407320) = box27031_9_gram92_run0 :=
  box27031_9_gram92_run0_eq

private def box27031_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram92_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram92_left : Option (Grid 12) := box27031_9_gram92_leftRows.map Grid.ofRows
private theorem box27031_9_gram92_left_eq : splitChild? row27031Orientation.signs box27031_9_gram92_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram92_left := by decide +kernel

private def box27031_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram92_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram92_right : Option (Grid 12) := box27031_9_gram92_rightRows.map Grid.ofRows
private theorem box27031_9_gram92_right_eq : splitChild? row27031Orientation.signs box27031_9_gram92_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram92_right := by decide +kernel

private def box27031_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram92_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a1307130213032a0a3707340))).map Grid.toRows)
private def box27031_9_gram93_run0 : Option (Grid 12) := box27031_9_gram93_run0Rows.map Grid.ofRows
private theorem box27031_9_gram93_run0_eq : (box27031_9_gram92_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a1307130213032a0a3707340)) = box27031_9_gram93_run0 := by decide +kernel

private theorem box27031_9_gram93_run : box27031_9_gram92_left.bind (run row27031Orientation.signs 15 0xa094a9749074907292a1a971a4707140a430a1307130213032a0a3707340) = box27031_9_gram93_run0 :=
  box27031_9_gram93_run0_eq

def box27031_9_gram93 : Tree 12 := .close 15 0xa094a9749074907292a1a971a4707140a430a1307130213032a0a3707340
private theorem box27031_9_gram93_checked : box27031_9_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram92_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram93_run (by decide +kernel)

private def box27031_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram92_right.bind (run row27031Orientation.signs 8 0xa094a9749074907292a1a971a4707140))).map Grid.toRows)
private def box27031_9_gram94_run0 : Option (Grid 12) := box27031_9_gram94_run0Rows.map Grid.ofRows
private theorem box27031_9_gram94_run0_eq : (box27031_9_gram92_right.bind (run row27031Orientation.signs 8 0xa094a9749074907292a1a971a4707140)) = box27031_9_gram94_run0 := by decide +kernel

private theorem box27031_9_gram94_run : box27031_9_gram92_right.bind (run row27031Orientation.signs 8 0xa094a9749074907292a1a971a4707140) = box27031_9_gram94_run0 :=
  box27031_9_gram94_run0_eq

def box27031_9_gram94 : Tree 12 := .close 8 0xa094a9749074907292a1a971a4707140
private theorem box27031_9_gram94_checked : box27031_9_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram94_run (by decide +kernel)

def box27031_9_gram92 : Tree 12 := .split 8 0x9174a430a1307130a320a27073407320 4 7 (-138420428953119) box27031_9_gram93 box27031_9_gram94
private theorem box27031_9_gram92_checked : box27031_9_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram92_run box27031_9_gram92_left_eq box27031_9_gram92_right_eq box27031_9_gram93_checked box27031_9_gram94_checked

def box27031_9_gram88 : Tree 12 := .split 7 0x42314230213032a0a270a410a310 0 7 (138420428953118) box27031_9_gram89 box27031_9_gram92
private theorem box27031_9_gram88_checked : box27031_9_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram88_run box27031_9_gram88_left_eq box27031_9_gram88_right_eq box27031_9_gram89_checked box27031_9_gram92_checked

def box27031_9_gram84 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram85 box27031_9_gram88
private theorem box27031_9_gram84_checked : box27031_9_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram84_run box27031_9_gram84_left_eq box27031_9_gram84_right_eq box27031_9_gram85_checked box27031_9_gram88_checked

def box27031_9_gram74 : Tree 12 := .split 0 0x0 4 7 (-161441033371360) box27031_9_gram75 box27031_9_gram84
private theorem box27031_9_gram74_checked : box27031_9_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram74_run box27031_9_gram74_left_eq box27031_9_gram74_right_eq box27031_9_gram75_checked box27031_9_gram84_checked

private def box27031_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram73_right.bind (run row27031Orientation.signs 3 0x427373407320))).map Grid.toRows)
private def box27031_9_gram95_run0 : Option (Grid 12) := box27031_9_gram95_run0Rows.map Grid.ofRows
private theorem box27031_9_gram95_run0_eq : (box27031_9_gram73_right.bind (run row27031Orientation.signs 3 0x427373407320)) = box27031_9_gram95_run0 := by decide +kernel

private theorem box27031_9_gram95_run : box27031_9_gram73_right.bind (run row27031Orientation.signs 3 0x427373407320) = box27031_9_gram95_run0 :=
  box27031_9_gram95_run0_eq

private def box27031_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram95_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram95_left : Option (Grid 12) := box27031_9_gram95_leftRows.map Grid.ofRows
private theorem box27031_9_gram95_left_eq : splitChild? row27031Orientation.signs box27031_9_gram95_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram95_left := by decide +kernel

private def box27031_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram95_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram95_right : Option (Grid 12) := box27031_9_gram95_rightRows.map Grid.ofRows
private theorem box27031_9_gram95_right_eq : splitChild? row27031Orientation.signs box27031_9_gram95_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram95_right := by decide +kernel

private def box27031_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram95_left.bind (run row27031Orientation.signs 24 0x21402130421032104297219792a1a9717431a13071302130a320917442737431a2703270734071947032327073407140))).map Grid.toRows)
private def box27031_9_gram96_run0 : Option (Grid 12) := box27031_9_gram96_run0Rows.map Grid.ofRows
private theorem box27031_9_gram96_run0_eq : (box27031_9_gram95_left.bind (run row27031Orientation.signs 24 0x21402130421032104297219792a1a9717431a13071302130a320917442737431a2703270734071947032327073407140)) = box27031_9_gram96_run0 := by decide +kernel

private theorem box27031_9_gram96_run : box27031_9_gram95_left.bind (run row27031Orientation.signs 24 0x21402130421032104297219792a1a9717431a13071302130a320917442737431a2703270734071947032327073407140) = box27031_9_gram96_run0 :=
  box27031_9_gram96_run0_eq

def box27031_9_gram96 : Tree 12 := .close 24 0x21402130421032104297219792a1a9717431a13071302130a320917442737431a2703270734071947032327073407140
private theorem box27031_9_gram96_checked : box27031_9_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram96_run (by decide +kernel)

private theorem box27031_9_gram97_run : box27031_9_gram95_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram95_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram95_right

private def box27031_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram95_right 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram97_left : Option (Grid 12) := box27031_9_gram97_leftRows.map Grid.ofRows
private theorem box27031_9_gram97_left_eq : splitChild? row27031Orientation.signs box27031_9_gram95_right 0 0 0 10 (-136990246229560) false = box27031_9_gram97_left := by decide +kernel

private def box27031_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram95_right 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram97_right : Option (Grid 12) := box27031_9_gram97_rightRows.map Grid.ofRows
private theorem box27031_9_gram97_right_eq : splitChild? row27031Orientation.signs box27031_9_gram95_right 0 0 0 10 (-136990246229560) true = box27031_9_gram97_right := by decide +kernel

private def box27031_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram97_left.bind (run row27031Orientation.signs 24 0x3120214021433240429792a1423121303240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310))).map Grid.toRows)
private def box27031_9_gram98_run0 : Option (Grid 12) := box27031_9_gram98_run0Rows.map Grid.ofRows
private theorem box27031_9_gram98_run0_eq : (box27031_9_gram97_left.bind (run row27031Orientation.signs 24 0x3120214021433240429792a1423121303240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310)) = box27031_9_gram98_run0 := by decide +kernel

private theorem box27031_9_gram98_run : box27031_9_gram97_left.bind (run row27031Orientation.signs 24 0x3120214021433240429792a1423121303240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310) = box27031_9_gram98_run0 :=
  box27031_9_gram98_run0_eq

def box27031_9_gram98 : Tree 12 := .close 24 0x3120214021433240429792a1423121303240429792a14231213091a4a97432a021a0a430a130a320a270a230a410a310
private theorem box27031_9_gram98_checked : box27031_9_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram97_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram98_run (by decide +kernel)

private def box27031_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram97_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_9_gram99_run0 : Option (Grid 12) := box27031_9_gram99_run0Rows.map Grid.ofRows
private theorem box27031_9_gram99_run0_eq : (box27031_9_gram97_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_9_gram99_run0 := by decide +kernel

private theorem box27031_9_gram99_run : box27031_9_gram97_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_9_gram99_run0 :=
  box27031_9_gram99_run0_eq

private def box27031_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram99_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box27031_9_gram99_left : Option (Grid 12) := box27031_9_gram99_leftRows.map Grid.ofRows
private theorem box27031_9_gram99_left_eq : splitChild? row27031Orientation.signs box27031_9_gram99_run0 0 0 0 7 (184461637789600) false = box27031_9_gram99_left := by decide +kernel

private def box27031_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram99_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box27031_9_gram99_right : Option (Grid 12) := box27031_9_gram99_rightRows.map Grid.ofRows
private theorem box27031_9_gram99_right_eq : splitChild? row27031Orientation.signs box27031_9_gram99_run0 0 0 0 7 (184461637789600) true = box27031_9_gram99_right := by decide +kernel

private def box27031_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram99_left.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a021a0a370a2707140))).map Grid.toRows)
private def box27031_9_gram100_run0 : Option (Grid 12) := box27031_9_gram100_run0Rows.map Grid.ofRows
private theorem box27031_9_gram100_run0_eq : (box27031_9_gram99_left.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a021a0a370a2707140)) = box27031_9_gram100_run0 := by decide +kernel

private theorem box27031_9_gram100_run : box27031_9_gram99_left.bind (run row27031Orientation.signs 11 0x4231a430a1302130a320917432a021a0a370a2707140) = box27031_9_gram100_run0 :=
  box27031_9_gram100_run0_eq

private def box27031_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram100_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram100_left : Option (Grid 12) := box27031_9_gram100_leftRows.map Grid.ofRows
private theorem box27031_9_gram100_left_eq : splitChild? row27031Orientation.signs box27031_9_gram100_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram100_left := by decide +kernel

private def box27031_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram100_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram100_right : Option (Grid 12) := box27031_9_gram100_rightRows.map Grid.ofRows
private theorem box27031_9_gram100_right_eq : splitChild? row27031Orientation.signs box27031_9_gram100_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram100_right := by decide +kernel

private def box27031_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_9_gram101_run0 : Option (Grid 12) := box27031_9_gram101_run0Rows.map Grid.ofRows
private theorem box27031_9_gram101_run0_eq : (box27031_9_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_9_gram101_run0 := by decide +kernel

private theorem box27031_9_gram101_run : box27031_9_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_9_gram101_run0 :=
  box27031_9_gram101_run0_eq

def box27031_9_gram101 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_9_gram101_checked : box27031_9_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram101_run (by decide +kernel)

private def box27031_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram100_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47042707140))).map Grid.toRows)
private def box27031_9_gram102_run0 : Option (Grid 12) := box27031_9_gram102_run0Rows.map Grid.ofRows
private theorem box27031_9_gram102_run0_eq : (box27031_9_gram100_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47042707140)) = box27031_9_gram102_run0 := by decide +kernel

private theorem box27031_9_gram102_run : box27031_9_gram100_right.bind (run row27031Orientation.signs 8 0x429792a4a97492a1a971a47042707140) = box27031_9_gram102_run0 :=
  box27031_9_gram102_run0_eq

def box27031_9_gram102 : Tree 12 := .close 8 0x429792a4a97492a1a971a47042707140
private theorem box27031_9_gram102_checked : box27031_9_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram102_run (by decide +kernel)

def box27031_9_gram100 : Tree 12 := .split 11 0x4231a430a1302130a320917432a021a0a370a2707140 4 7 (-138420428953119) box27031_9_gram101 box27031_9_gram102
private theorem box27031_9_gram100_checked : box27031_9_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram100_run box27031_9_gram100_left_eq box27031_9_gram100_right_eq box27031_9_gram101_checked box27031_9_gram102_checked

private def box27031_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram99_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a320917432a021a0a370a27071307320))).map Grid.toRows)
private def box27031_9_gram103_run0 : Option (Grid 12) := box27031_9_gram103_run0Rows.map Grid.ofRows
private theorem box27031_9_gram103_run0_eq : (box27031_9_gram99_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a320917432a021a0a370a27071307320)) = box27031_9_gram103_run0 := by decide +kernel

private theorem box27031_9_gram103_run : box27031_9_gram99_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a320917432a021a0a370a27071307320) = box27031_9_gram103_run0 :=
  box27031_9_gram103_run0_eq

def box27031_9_gram103 : Tree 12 := .close 16 0x43212140429792a1a9714231a1302130a320917432a021a0a370a27071307320
private theorem box27031_9_gram103_checked : box27031_9_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram103_run (by decide +kernel)

def box27031_9_gram99 : Tree 12 := .split 2 0xa410a310 0 7 (184461637789600) box27031_9_gram100 box27031_9_gram103
private theorem box27031_9_gram99_checked : box27031_9_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram99_run box27031_9_gram99_left_eq box27031_9_gram99_right_eq box27031_9_gram100_checked box27031_9_gram103_checked

def box27031_9_gram97 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram98 box27031_9_gram99
private theorem box27031_9_gram97_checked : box27031_9_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram95_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram97_run box27031_9_gram97_left_eq box27031_9_gram97_right_eq box27031_9_gram98_checked box27031_9_gram99_checked

def box27031_9_gram95 : Tree 12 := .split 3 0x427373407320 4 7 (-161441033371360) box27031_9_gram96 box27031_9_gram97
private theorem box27031_9_gram95_checked : box27031_9_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram95_run box27031_9_gram95_left_eq box27031_9_gram95_right_eq box27031_9_gram96_checked box27031_9_gram97_checked

def box27031_9_gram73 : Tree 12 := .split 0 0x0 0 7 (161441033371359) box27031_9_gram74 box27031_9_gram95
private theorem box27031_9_gram73_checked : box27031_9_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram73_run box27031_9_gram73_left_eq box27031_9_gram73_right_eq box27031_9_gram74_checked box27031_9_gram95_checked

def box27031_9_gram65 : Tree 12 := .split 1 0x7194 0 10 (-160487578222320) box27031_9_gram66 box27031_9_gram73
private theorem box27031_9_gram65_checked : box27031_9_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram65_run box27031_9_gram65_left_eq box27031_9_gram65_right_eq box27031_9_gram66_checked box27031_9_gram73_checked

private theorem box27031_9_gram104_run : box27031_9_gram64_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram64_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram64_right

private def box27031_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram64_right 0 0 0 10 (-160487578222320) false).map Grid.toRows)
private def box27031_9_gram104_left : Option (Grid 12) := box27031_9_gram104_leftRows.map Grid.ofRows
private theorem box27031_9_gram104_left_eq : splitChild? row27031Orientation.signs box27031_9_gram64_right 0 0 0 10 (-160487578222320) false = box27031_9_gram104_left := by decide +kernel

private def box27031_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram64_right 0 0 0 10 (-160487578222320) true).map Grid.toRows)
private def box27031_9_gram104_right : Option (Grid 12) := box27031_9_gram104_rightRows.map Grid.ofRows
private theorem box27031_9_gram104_right_eq : splitChild? row27031Orientation.signs box27031_9_gram64_right 0 0 0 10 (-160487578222320) true = box27031_9_gram104_right := by decide +kernel

private def box27031_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram104_left.bind (run row27031Orientation.signs 11 0x42314230213032102150a23050a1a341a130a320a410))).map Grid.toRows)
private def box27031_9_gram105_run0 : Option (Grid 12) := box27031_9_gram105_run0Rows.map Grid.ofRows
private theorem box27031_9_gram105_run0_eq : (box27031_9_gram104_left.bind (run row27031Orientation.signs 11 0x42314230213032102150a23050a1a341a130a320a410)) = box27031_9_gram105_run0 := by decide +kernel

private theorem box27031_9_gram105_run : box27031_9_gram104_left.bind (run row27031Orientation.signs 11 0x42314230213032102150a23050a1a341a130a320a410) = box27031_9_gram105_run0 :=
  box27031_9_gram105_run0_eq

private def box27031_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram105_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box27031_9_gram105_left : Option (Grid 12) := box27031_9_gram105_leftRows.map Grid.ofRows
private theorem box27031_9_gram105_left_eq : splitChild? row27031Orientation.signs box27031_9_gram105_run0 0 0 0 7 (161441033371359) false = box27031_9_gram105_left := by decide +kernel

private def box27031_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram105_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box27031_9_gram105_right : Option (Grid 12) := box27031_9_gram105_rightRows.map Grid.ofRows
private theorem box27031_9_gram105_right_eq : splitChild? row27031Orientation.signs box27031_9_gram105_run0 0 0 0 7 (161441033371359) true = box27031_9_gram105_right := by decide +kernel

private def box27031_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram105_left.bind (run row27031Orientation.signs 6 0x742042a7a471427071407120))).map Grid.toRows)
private def box27031_9_gram106_run0 : Option (Grid 12) := box27031_9_gram106_run0Rows.map Grid.ofRows
private theorem box27031_9_gram106_run0_eq : (box27031_9_gram105_left.bind (run row27031Orientation.signs 6 0x742042a7a471427071407120)) = box27031_9_gram106_run0 := by decide +kernel

private theorem box27031_9_gram106_run : box27031_9_gram105_left.bind (run row27031Orientation.signs 6 0x742042a7a471427071407120) = box27031_9_gram106_run0 :=
  box27031_9_gram106_run0_eq

def box27031_9_gram106 : Tree 12 := .close 6 0x742042a7a471427071407120
private theorem box27031_9_gram106_checked : box27031_9_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram106_run (by decide +kernel)

private def box27031_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram105_right.bind (run row27031Orientation.signs 3 0x10a5a072a270))).map Grid.toRows)
private def box27031_9_gram107_run0 : Option (Grid 12) := box27031_9_gram107_run0Rows.map Grid.ofRows
private theorem box27031_9_gram107_run0_eq : (box27031_9_gram105_right.bind (run row27031Orientation.signs 3 0x10a5a072a270)) = box27031_9_gram107_run0 := by decide +kernel

private theorem box27031_9_gram107_run : box27031_9_gram105_right.bind (run row27031Orientation.signs 3 0x10a5a072a270) = box27031_9_gram107_run0 :=
  box27031_9_gram107_run0_eq

def box27031_9_gram107 : Tree 12 := .close 3 0x10a5a072a270
private theorem box27031_9_gram107_checked : box27031_9_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram107_run (by decide +kernel)

def box27031_9_gram105 : Tree 12 := .split 11 0x42314230213032102150a23050a1a341a130a320a410 0 7 (161441033371359) box27031_9_gram106 box27031_9_gram107
private theorem box27031_9_gram105_checked : box27031_9_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram105_run box27031_9_gram105_left_eq box27031_9_gram105_right_eq box27031_9_gram106_checked box27031_9_gram107_checked

private def box27031_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram104_right.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_9_gram108_run0 : Option (Grid 12) := box27031_9_gram108_run0Rows.map Grid.ofRows
private theorem box27031_9_gram108_run0_eq : (box27031_9_gram104_right.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_9_gram108_run0 := by decide +kernel

private theorem box27031_9_gram108_run : box27031_9_gram104_right.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_9_gram108_run0 :=
  box27031_9_gram108_run0_eq

private def box27031_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram108_run0 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box27031_9_gram108_left : Option (Grid 12) := box27031_9_gram108_leftRows.map Grid.ofRows
private theorem box27031_9_gram108_left_eq : splitChild? row27031Orientation.signs box27031_9_gram108_run0 0 0 0 7 (161441033371359) false = box27031_9_gram108_left := by decide +kernel

private def box27031_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram108_run0 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box27031_9_gram108_right : Option (Grid 12) := box27031_9_gram108_rightRows.map Grid.ofRows
private theorem box27031_9_gram108_right_eq : splitChild? row27031Orientation.signs box27031_9_gram108_run0 0 0 0 7 (161441033371359) true = box27031_9_gram108_right := by decide +kernel

private def box27031_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_9_gram109_run0 : Option (Grid 12) := box27031_9_gram109_run0Rows.map Grid.ofRows
private theorem box27031_9_gram109_run0_eq : (box27031_9_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_9_gram109_run0 := by decide +kernel

private theorem box27031_9_gram109_run : box27031_9_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_9_gram109_run0 :=
  box27031_9_gram109_run0_eq

private def box27031_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram109_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram109_left : Option (Grid 12) := box27031_9_gram109_leftRows.map Grid.ofRows
private theorem box27031_9_gram109_left_eq : splitChild? row27031Orientation.signs box27031_9_gram109_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram109_left := by decide +kernel

private def box27031_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram109_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram109_right : Option (Grid 12) := box27031_9_gram109_rightRows.map Grid.ofRows
private theorem box27031_9_gram109_right_eq : splitChild? row27031Orientation.signs box27031_9_gram109_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram109_right := by decide +kernel

private theorem box27031_9_gram110_run : box27031_9_gram109_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram109_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram109_left

private def box27031_9_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram109_left 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram110_left : Option (Grid 12) := box27031_9_gram110_leftRows.map Grid.ofRows
private theorem box27031_9_gram110_left_eq : splitChild? row27031Orientation.signs box27031_9_gram109_left 0 0 0 10 (-136990246229560) false = box27031_9_gram110_left := by decide +kernel

private def box27031_9_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram109_left 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram110_right : Option (Grid 12) := box27031_9_gram110_rightRows.map Grid.ofRows
private theorem box27031_9_gram110_right_eq : splitChild? row27031Orientation.signs box27031_9_gram109_left 0 0 0 10 (-136990246229560) true = box27031_9_gram110_right := by decide +kernel

private def box27031_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram110_left.bind (run row27031Orientation.signs 12 0x432132a04270214042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_9_gram111_run0 : Option (Grid 12) := box27031_9_gram111_run0Rows.map Grid.ofRows
private theorem box27031_9_gram111_run0_eq : (box27031_9_gram110_left.bind (run row27031Orientation.signs 12 0x432132a04270214042302130a32042a732a0a470a230a310)) = box27031_9_gram111_run0 := by decide +kernel

private theorem box27031_9_gram111_run : box27031_9_gram110_left.bind (run row27031Orientation.signs 12 0x432132a04270214042302130a32042a732a0a470a230a310) = box27031_9_gram111_run0 :=
  box27031_9_gram111_run0_eq

def box27031_9_gram111 : Tree 12 := .close 12 0x432132a04270214042302130a32042a732a0a470a230a310
private theorem box27031_9_gram111_checked : box27031_9_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram110_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram111_run (by decide +kernel)

private def box27031_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram110_right.bind (run row27031Orientation.signs 10 0x7042423132a042302130a32042a732a0a470a270))).map Grid.toRows)
private def box27031_9_gram112_run0 : Option (Grid 12) := box27031_9_gram112_run0Rows.map Grid.ofRows
private theorem box27031_9_gram112_run0_eq : (box27031_9_gram110_right.bind (run row27031Orientation.signs 10 0x7042423132a042302130a32042a732a0a470a270)) = box27031_9_gram112_run0 := by decide +kernel

private theorem box27031_9_gram112_run : box27031_9_gram110_right.bind (run row27031Orientation.signs 10 0x7042423132a042302130a32042a732a0a470a270) = box27031_9_gram112_run0 :=
  box27031_9_gram112_run0_eq

def box27031_9_gram112 : Tree 12 := .close 10 0x7042423132a042302130a32042a732a0a470a270
private theorem box27031_9_gram112_checked : box27031_9_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram110_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram112_run (by decide +kernel)

def box27031_9_gram110 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram111 box27031_9_gram112
private theorem box27031_9_gram110_checked : box27031_9_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram110_run box27031_9_gram110_left_eq box27031_9_gram110_right_eq box27031_9_gram111_checked box27031_9_gram112_checked

private def box27031_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram109_right.bind (run row27031Orientation.signs 11 0x3241423132a04270213042a7a230742042a7a341a470))).map Grid.toRows)
private def box27031_9_gram113_run0 : Option (Grid 12) := box27031_9_gram113_run0Rows.map Grid.ofRows
private theorem box27031_9_gram113_run0_eq : (box27031_9_gram109_right.bind (run row27031Orientation.signs 11 0x3241423132a04270213042a7a230742042a7a341a470)) = box27031_9_gram113_run0 := by decide +kernel

private theorem box27031_9_gram113_run : box27031_9_gram109_right.bind (run row27031Orientation.signs 11 0x3241423132a04270213042a7a230742042a7a341a470) = box27031_9_gram113_run0 :=
  box27031_9_gram113_run0_eq

def box27031_9_gram113 : Tree 12 := .close 11 0x3241423132a04270213042a7a230742042a7a341a470
private theorem box27031_9_gram113_checked : box27031_9_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram113_run (by decide +kernel)

def box27031_9_gram109 : Tree 12 := .split 3 0x423032a0a270 4 7 (-69358615698396) box27031_9_gram110 box27031_9_gram113
private theorem box27031_9_gram109_checked : box27031_9_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram109_run box27031_9_gram109_left_eq box27031_9_gram109_right_eq box27031_9_gram110_checked box27031_9_gram113_checked

private def box27031_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram108_right.bind (run row27031Orientation.signs 3 0xa320a2707320))).map Grid.toRows)
private def box27031_9_gram114_run0 : Option (Grid 12) := box27031_9_gram114_run0Rows.map Grid.ofRows
private theorem box27031_9_gram114_run0_eq : (box27031_9_gram108_right.bind (run row27031Orientation.signs 3 0xa320a2707320)) = box27031_9_gram114_run0 := by decide +kernel

private theorem box27031_9_gram114_run : box27031_9_gram108_right.bind (run row27031Orientation.signs 3 0xa320a2707320) = box27031_9_gram114_run0 :=
  box27031_9_gram114_run0_eq

private def box27031_9_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram114_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box27031_9_gram114_left : Option (Grid 12) := box27031_9_gram114_leftRows.map Grid.ofRows
private theorem box27031_9_gram114_left_eq : splitChild? row27031Orientation.signs box27031_9_gram114_run0 0 0 4 7 (-69358615698396) false = box27031_9_gram114_left := by decide +kernel

private def box27031_9_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram114_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box27031_9_gram114_right : Option (Grid 12) := box27031_9_gram114_rightRows.map Grid.ofRows
private theorem box27031_9_gram114_right_eq : splitChild? row27031Orientation.signs box27031_9_gram114_run0 0 0 4 7 (-69358615698396) true = box27031_9_gram114_right := by decide +kernel

private theorem box27031_9_gram115_run : box27031_9_gram114_left.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram114_left :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram114_left

private def box27031_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram114_left 0 0 0 10 (-136990246229560) false).map Grid.toRows)
private def box27031_9_gram115_left : Option (Grid 12) := box27031_9_gram115_leftRows.map Grid.ofRows
private theorem box27031_9_gram115_left_eq : splitChild? row27031Orientation.signs box27031_9_gram114_left 0 0 0 10 (-136990246229560) false = box27031_9_gram115_left := by decide +kernel

private def box27031_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram114_left 0 0 0 10 (-136990246229560) true).map Grid.toRows)
private def box27031_9_gram115_right : Option (Grid 12) := box27031_9_gram115_rightRows.map Grid.ofRows
private theorem box27031_9_gram115_right_eq : splitChild? row27031Orientation.signs box27031_9_gram114_left 0 0 0 10 (-136990246229560) true = box27031_9_gram115_right := by decide +kernel

private def box27031_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram115_left.bind (run row27031Orientation.signs 30 0x429792a4a974a27442313240a43021307420a32042103210a2742143423132a021a0a4304230a1302130a32042a732a0a270a430a230a320a410a310))).map Grid.toRows)
private def box27031_9_gram116_run0 : Option (Grid 12) := box27031_9_gram116_run0Rows.map Grid.ofRows
private theorem box27031_9_gram116_run0_eq : (box27031_9_gram115_left.bind (run row27031Orientation.signs 30 0x429792a4a974a27442313240a43021307420a32042103210a2742143423132a021a0a4304230a1302130a32042a732a0a270a430a230a320a410a310)) = box27031_9_gram116_run0 := by decide +kernel

private theorem box27031_9_gram116_run : box27031_9_gram115_left.bind (run row27031Orientation.signs 30 0x429792a4a974a27442313240a43021307420a32042103210a2742143423132a021a0a4304230a1302130a32042a732a0a270a430a230a320a410a310) = box27031_9_gram116_run0 :=
  box27031_9_gram116_run0_eq

def box27031_9_gram116 : Tree 12 := .close 30 0x429792a4a974a27442313240a43021307420a32042103210a2742143423132a021a0a4304230a1302130a32042a732a0a270a430a230a320a410a310
private theorem box27031_9_gram116_checked : box27031_9_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram115_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram116_run (by decide +kernel)

private def box27031_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram115_right.bind (run row27031Orientation.signs 6 0x42314230213073a032a0a310))).map Grid.toRows)
private def box27031_9_gram117_run0 : Option (Grid 12) := box27031_9_gram117_run0Rows.map Grid.ofRows
private theorem box27031_9_gram117_run0_eq : (box27031_9_gram115_right.bind (run row27031Orientation.signs 6 0x42314230213073a032a0a310)) = box27031_9_gram117_run0 := by decide +kernel

private theorem box27031_9_gram117_run : box27031_9_gram115_right.bind (run row27031Orientation.signs 6 0x42314230213073a032a0a310) = box27031_9_gram117_run0 :=
  box27031_9_gram117_run0_eq

private def box27031_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram117_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box27031_9_gram117_left : Option (Grid 12) := box27031_9_gram117_leftRows.map Grid.ofRows
private theorem box27031_9_gram117_left_eq : splitChild? row27031Orientation.signs box27031_9_gram117_run0 0 0 0 7 (184461637789600) false = box27031_9_gram117_left := by decide +kernel

private def box27031_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram117_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box27031_9_gram117_right : Option (Grid 12) := box27031_9_gram117_rightRows.map Grid.ofRows
private theorem box27031_9_gram117_right_eq : splitChild? row27031Orientation.signs box27031_9_gram117_run0 0 0 0 7 (184461637789600) true = box27031_9_gram117_right := by decide +kernel

private def box27031_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram117_left.bind (run row27031Orientation.signs 15 0x927492a1a97174a042a0a470a270a1309174a074a471a370734071407130))).map Grid.toRows)
private def box27031_9_gram118_run0 : Option (Grid 12) := box27031_9_gram118_run0Rows.map Grid.ofRows
private theorem box27031_9_gram118_run0_eq : (box27031_9_gram117_left.bind (run row27031Orientation.signs 15 0x927492a1a97174a042a0a470a270a1309174a074a471a370734071407130)) = box27031_9_gram118_run0 := by decide +kernel

private theorem box27031_9_gram118_run : box27031_9_gram117_left.bind (run row27031Orientation.signs 15 0x927492a1a97174a042a0a470a270a1309174a074a471a370734071407130) = box27031_9_gram118_run0 :=
  box27031_9_gram118_run0_eq

def box27031_9_gram118 : Tree 12 := .close 15 0x927492a1a97174a042a0a470a270a1309174a074a471a370734071407130
private theorem box27031_9_gram118_checked : box27031_9_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram117_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram118_run (by decide +kernel)

private def box27031_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram117_right.bind (run row27031Orientation.signs 27 0x2140213042104297214392a13240a130a3204297a974917492a1a430a13071302130917473a032a0a370a27042707340714071307320))).map Grid.toRows)
private def box27031_9_gram119_run0 : Option (Grid 12) := box27031_9_gram119_run0Rows.map Grid.ofRows
private theorem box27031_9_gram119_run0_eq : (box27031_9_gram117_right.bind (run row27031Orientation.signs 27 0x2140213042104297214392a13240a130a3204297a974917492a1a430a13071302130917473a032a0a370a27042707340714071307320)) = box27031_9_gram119_run0 := by decide +kernel

private theorem box27031_9_gram119_run : box27031_9_gram117_right.bind (run row27031Orientation.signs 27 0x2140213042104297214392a13240a130a3204297a974917492a1a430a13071302130917473a032a0a370a27042707340714071307320) = box27031_9_gram119_run0 :=
  box27031_9_gram119_run0_eq

def box27031_9_gram119 : Tree 12 := .close 27 0x2140213042104297214392a13240a130a3204297a974917492a1a430a13071302130917473a032a0a370a27042707340714071307320
private theorem box27031_9_gram119_checked : box27031_9_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram119_run (by decide +kernel)

def box27031_9_gram117 : Tree 12 := .split 6 0x42314230213073a032a0a310 0 7 (184461637789600) box27031_9_gram118 box27031_9_gram119
private theorem box27031_9_gram117_checked : box27031_9_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram117_run box27031_9_gram117_left_eq box27031_9_gram117_right_eq box27031_9_gram118_checked box27031_9_gram119_checked

def box27031_9_gram115 : Tree 12 := .split 0 0x0 0 10 (-136990246229560) box27031_9_gram116 box27031_9_gram117
private theorem box27031_9_gram115_checked : box27031_9_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram115_run box27031_9_gram115_left_eq box27031_9_gram115_right_eq box27031_9_gram116_checked box27031_9_gram117_checked

private def box27031_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram114_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a341a470))).map Grid.toRows)
private def box27031_9_gram120_run0 : Option (Grid 12) := box27031_9_gram120_run0Rows.map Grid.ofRows
private theorem box27031_9_gram120_run0_eq : (box27031_9_gram114_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a341a470)) = box27031_9_gram120_run0 := by decide +kernel

private theorem box27031_9_gram120_run : box27031_9_gram114_right.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a341a470) = box27031_9_gram120_run0 :=
  box27031_9_gram120_run0_eq

def box27031_9_gram120 : Tree 12 := .close 8 0x704242314230213042a732a0a341a470
private theorem box27031_9_gram120_checked : box27031_9_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram120_run (by decide +kernel)

def box27031_9_gram114 : Tree 12 := .split 3 0xa320a2707320 4 7 (-69358615698396) box27031_9_gram115 box27031_9_gram120
private theorem box27031_9_gram114_checked : box27031_9_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram114_run box27031_9_gram114_left_eq box27031_9_gram114_right_eq box27031_9_gram115_checked box27031_9_gram120_checked

def box27031_9_gram108 : Tree 12 := .split 3 0xa130a410a310 0 7 (161441033371359) box27031_9_gram109 box27031_9_gram114
private theorem box27031_9_gram108_checked : box27031_9_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram104_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram108_run box27031_9_gram108_left_eq box27031_9_gram108_right_eq box27031_9_gram109_checked box27031_9_gram114_checked

def box27031_9_gram104 : Tree 12 := .split 0 0x0 0 10 (-160487578222320) box27031_9_gram105 box27031_9_gram108
private theorem box27031_9_gram104_checked : box27031_9_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram104_run box27031_9_gram104_left_eq box27031_9_gram104_right_eq box27031_9_gram105_checked box27031_9_gram108_checked

def box27031_9_gram64 : Tree 12 := .split 1 0x7320 4 7 (-115399824534878) box27031_9_gram65 box27031_9_gram104
theorem box27031_9_gram64_checked : box27031_9_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram64_run box27031_9_gram64_left_eq box27031_9_gram64_right_eq box27031_9_gram65_checked box27031_9_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

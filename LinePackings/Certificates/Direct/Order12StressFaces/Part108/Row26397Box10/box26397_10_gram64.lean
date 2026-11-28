module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds

/-! # Gram checks for row 26397 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_10_gram64_run : box26397_10_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram22_right

private def box26397_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram22_right 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box26397_10_gram64_left : Option (Grid 12) := box26397_10_gram64_leftRows.map Grid.ofRows
private theorem box26397_10_gram64_left_eq : splitChild? row26397Orientation.signs box26397_10_gram22_right 0 0 4 7 (-70267208676881) false = box26397_10_gram64_left := by decide +kernel

private def box26397_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram22_right 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box26397_10_gram64_right : Option (Grid 12) := box26397_10_gram64_rightRows.map Grid.ofRows
private theorem box26397_10_gram64_right_eq : splitChild? row26397Orientation.signs box26397_10_gram22_right 0 0 4 7 (-70267208676881) true = box26397_10_gram64_right := by decide +kernel

private theorem box26397_10_gram65_run : box26397_10_gram64_left.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram64_left :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram64_left

private def box26397_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram64_left 0 0 2 4 (-65488489776240) false).map Grid.toRows)
private def box26397_10_gram65_left : Option (Grid 12) := box26397_10_gram65_leftRows.map Grid.ofRows
private theorem box26397_10_gram65_left_eq : splitChild? row26397Orientation.signs box26397_10_gram64_left 0 0 2 4 (-65488489776240) false = box26397_10_gram65_left := by decide +kernel

private def box26397_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram64_left 0 0 2 4 (-65488489776240) true).map Grid.toRows)
private def box26397_10_gram65_right : Option (Grid 12) := box26397_10_gram65_rightRows.map Grid.ofRows
private theorem box26397_10_gram65_right_eq : splitChild? row26397Orientation.signs box26397_10_gram64_left 0 0 2 4 (-65488489776240) true = box26397_10_gram65_right := by decide +kernel

private theorem box26397_10_gram66_run : box26397_10_gram65_left.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram65_left :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram65_left

private def box26397_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram65_left 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26397_10_gram66_left : Option (Grid 12) := box26397_10_gram66_leftRows.map Grid.ofRows
private theorem box26397_10_gram66_left_eq : splitChild? row26397Orientation.signs box26397_10_gram65_left 0 0 4 7 (-93197953583197) false = box26397_10_gram66_left := by decide +kernel

private def box26397_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram65_left 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26397_10_gram66_right : Option (Grid 12) := box26397_10_gram66_rightRows.map Grid.ofRows
private theorem box26397_10_gram66_right_eq : splitChild? row26397Orientation.signs box26397_10_gram65_left 0 0 4 7 (-93197953583197) true = box26397_10_gram66_right := by decide +kernel

private def box26397_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram66_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642))).map Grid.toRows)
private def box26397_10_gram67_run0 : Option (Grid 12) := box26397_10_gram67_run0Rows.map Grid.ofRows
private theorem box26397_10_gram67_run0_eq : (box26397_10_gram66_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642)) = box26397_10_gram67_run0 := by decide +kernel

private theorem box26397_10_gram67_run : box26397_10_gram66_left.bind (run row26397Orientation.signs 5 0x9164a784967492747642) = box26397_10_gram67_run0 :=
  box26397_10_gram67_run0_eq

private def box26397_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram67_run0 0 0 2 4 (-86029875232235) false).map Grid.toRows)
private def box26397_10_gram67_left : Option (Grid 12) := box26397_10_gram67_leftRows.map Grid.ofRows
private theorem box26397_10_gram67_left_eq : splitChild? row26397Orientation.signs box26397_10_gram67_run0 0 0 2 4 (-86029875232235) false = box26397_10_gram67_left := by decide +kernel

private def box26397_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram67_run0 0 0 2 4 (-86029875232235) true).map Grid.toRows)
private def box26397_10_gram67_right : Option (Grid 12) := box26397_10_gram67_rightRows.map Grid.ofRows
private theorem box26397_10_gram67_right_eq : splitChild? row26397Orientation.signs box26397_10_gram67_run0 0 0 2 4 (-86029875232235) true = box26397_10_gram67_right := by decide +kernel

private def box26397_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram67_left.bind (run row26397Orientation.signs 32 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b3877364a2935293b96260429532b4718471b261b061634032407140614021407120631032102194b0749164529360727042a6977094967492747642904232402140))).map Grid.toRows)
private def box26397_10_gram68_run0 : Option (Grid 12) := box26397_10_gram68_run0Rows.map Grid.ofRows
private theorem box26397_10_gram68_run0_eq : (box26397_10_gram67_left.bind (run row26397Orientation.signs 32 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b3877364a2935293b96260429532b4718471b261b061634032407140614021407120631032102194b0749164529360727042a6977094967492747642904232402140)) = box26397_10_gram68_run0 := by decide +kernel

private def box26397_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram68_run0.bind (run row26397Orientation.signs 32 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b387))).map Grid.toRows)
private def box26397_10_gram68_run32 : Option (Grid 12) := box26397_10_gram68_run32Rows.map Grid.ofRows
private theorem box26397_10_gram68_run32_eq : (box26397_10_gram68_run0.bind (run row26397Orientation.signs 32 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b387)) = box26397_10_gram68_run32 := by decide +kernel

private def box26397_10_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram68_run32.bind (run row26397Orientation.signs 23 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8))).map Grid.toRows)
private def box26397_10_gram68_run64 : Option (Grid 12) := box26397_10_gram68_run64Rows.map Grid.ofRows
private theorem box26397_10_gram68_run64_eq : (box26397_10_gram68_run32.bind (run row26397Orientation.signs 23 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8)) = box26397_10_gram68_run64 := by decide +kernel

private theorem box26397_10_gram68_run : box26397_10_gram67_left.bind (run row26397Orientation.signs 87 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b3877364a2935293b96260429532b4718471b261b061634032407140614021407120631032102194b0749164529360727042a6977094967492747642904232402140) = box26397_10_gram68_run64 :=
  run_from_eq row26397Orientation.signs 32 55 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b3877364a2935293b96260429532b4718471b261b061634032407140614021407120631032102194b0749164529360727042a6977094967492747642904232402140 box26397_10_gram68_run0_eq (run_from_eq row26397Orientation.signs 32 23 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b387 box26397_10_gram68_run32_eq (box26397_10_gram68_run64_eq))

def box26397_10_gram68 : Tree 12 := .close 87 0x90b690a6b076a6b5b9a5a09496749074a693a0437642a0426042953265b16571b061634061404210321074a9a4b8ba97b497b476b9a5b1a5764290426042a732953275328432a13282714231213071203210ba97b9a5b9747364a293ba73a253b960b46063402130321075a9b3877364a2935293b96260429532b4718471b261b061634032407140614021407120631032102194b0749164529360727042a6977094967492747642904232402140
private theorem box26397_10_gram68_checked : box26397_10_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram68_run (by decide +kernel)

private def box26397_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram67_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274))).map Grid.toRows)
private def box26397_10_gram69_run0 : Option (Grid 12) := box26397_10_gram69_run0Rows.map Grid.ofRows
private theorem box26397_10_gram69_run0_eq : (box26397_10_gram67_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274)) = box26397_10_gram69_run0 := by decide +kernel

private theorem box26397_10_gram69_run : box26397_10_gram67_right.bind (run row26397Orientation.signs 6 0x312021433240321021949274) = box26397_10_gram69_run0 :=
  box26397_10_gram69_run0_eq

def box26397_10_gram69 : Tree 12 := .close 6 0x312021433240321021949274
private theorem box26397_10_gram69_checked : box26397_10_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram69_run (by decide +kernel)

def box26397_10_gram67 : Tree 12 := .split 5 0x9164a784967492747642 2 4 (-86029875232235) box26397_10_gram68 box26397_10_gram69
private theorem box26397_10_gram67_checked : box26397_10_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram67_run box26397_10_gram67_left_eq box26397_10_gram67_right_eq box26397_10_gram68_checked box26397_10_gram69_checked

private def box26397_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram66_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_10_gram70_run0 : Option (Grid 12) := box26397_10_gram70_run0Rows.map Grid.ofRows
private theorem box26397_10_gram70_run0_eq : (box26397_10_gram66_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_10_gram70_run0 := by decide +kernel

private theorem box26397_10_gram70_run : box26397_10_gram66_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_10_gram70_run0 :=
  box26397_10_gram70_run0_eq

private def box26397_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram70_run0 0 0 2 4 (-86029875232235) false).map Grid.toRows)
private def box26397_10_gram70_left : Option (Grid 12) := box26397_10_gram70_leftRows.map Grid.ofRows
private theorem box26397_10_gram70_left_eq : splitChild? row26397Orientation.signs box26397_10_gram70_run0 0 0 2 4 (-86029875232235) false = box26397_10_gram70_left := by decide +kernel

private def box26397_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram70_run0 0 0 2 4 (-86029875232235) true).map Grid.toRows)
private def box26397_10_gram70_right : Option (Grid 12) := box26397_10_gram70_rightRows.map Grid.ofRows
private theorem box26397_10_gram70_right_eq : splitChild? row26397Orientation.signs box26397_10_gram70_run0 0 0 2 4 (-86029875232235) true = box26397_10_gram70_right := by decide +kernel

private def box26397_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram70_left.bind (run row26397Orientation.signs 9 0x724070427420706460929042967492747642))).map Grid.toRows)
private def box26397_10_gram71_run0 : Option (Grid 12) := box26397_10_gram71_run0Rows.map Grid.ofRows
private theorem box26397_10_gram71_run0_eq : (box26397_10_gram70_left.bind (run row26397Orientation.signs 9 0x724070427420706460929042967492747642)) = box26397_10_gram71_run0 := by decide +kernel

private theorem box26397_10_gram71_run : box26397_10_gram70_left.bind (run row26397Orientation.signs 9 0x724070427420706460929042967492747642) = box26397_10_gram71_run0 :=
  box26397_10_gram71_run0_eq

def box26397_10_gram71 : Tree 12 := .close 9 0x724070427420706460929042967492747642
private theorem box26397_10_gram71_checked : box26397_10_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram71_run (by decide +kernel)

private def box26397_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram70_right.bind (run row26397Orientation.signs 5 0x90727062764290427042))).map Grid.toRows)
private def box26397_10_gram72_run0 : Option (Grid 12) := box26397_10_gram72_run0Rows.map Grid.ofRows
private theorem box26397_10_gram72_run0_eq : (box26397_10_gram70_right.bind (run row26397Orientation.signs 5 0x90727062764290427042)) = box26397_10_gram72_run0 := by decide +kernel

private theorem box26397_10_gram72_run : box26397_10_gram70_right.bind (run row26397Orientation.signs 5 0x90727062764290427042) = box26397_10_gram72_run0 :=
  box26397_10_gram72_run0_eq

def box26397_10_gram72 : Tree 12 := .close 5 0x90727062764290427042
private theorem box26397_10_gram72_checked : box26397_10_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram72_run (by decide +kernel)

def box26397_10_gram70 : Tree 12 := .split 4 0x6094967492747642 2 4 (-86029875232235) box26397_10_gram71 box26397_10_gram72
private theorem box26397_10_gram70_checked : box26397_10_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram70_run box26397_10_gram70_left_eq box26397_10_gram70_right_eq box26397_10_gram71_checked box26397_10_gram72_checked

def box26397_10_gram66 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box26397_10_gram67 box26397_10_gram70
private theorem box26397_10_gram66_checked : box26397_10_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram66_run box26397_10_gram66_left_eq box26397_10_gram66_right_eq box26397_10_gram67_checked box26397_10_gram70_checked

private theorem box26397_10_gram73_run : box26397_10_gram65_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram65_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram65_right

private def box26397_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram65_right 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box26397_10_gram73_left : Option (Grid 12) := box26397_10_gram73_leftRows.map Grid.ofRows
private theorem box26397_10_gram73_left_eq : splitChild? row26397Orientation.signs box26397_10_gram65_right 0 0 4 7 (-93197953583197) false = box26397_10_gram73_left := by decide +kernel

private def box26397_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram65_right 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box26397_10_gram73_right : Option (Grid 12) := box26397_10_gram73_rightRows.map Grid.ofRows
private theorem box26397_10_gram73_right_eq : splitChild? row26397Orientation.signs box26397_10_gram65_right 0 0 4 7 (-93197953583197) true = box26397_10_gram73_right := by decide +kernel

private def box26397_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram73_left.bind (run row26397Orientation.signs 19 0x4021427021402130742021947094906291323290216091406094906290429674927470627642))).map Grid.toRows)
private def box26397_10_gram74_run0 : Option (Grid 12) := box26397_10_gram74_run0Rows.map Grid.ofRows
private theorem box26397_10_gram74_run0_eq : (box26397_10_gram73_left.bind (run row26397Orientation.signs 19 0x4021427021402130742021947094906291323290216091406094906290429674927470627642)) = box26397_10_gram74_run0 := by decide +kernel

private theorem box26397_10_gram74_run : box26397_10_gram73_left.bind (run row26397Orientation.signs 19 0x4021427021402130742021947094906291323290216091406094906290429674927470627642) = box26397_10_gram74_run0 :=
  box26397_10_gram74_run0_eq

def box26397_10_gram74 : Tree 12 := .close 19 0x4021427021402130742021947094906291323290216091406094906290429674927470627642
private theorem box26397_10_gram74_checked : box26397_10_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram74_run (by decide +kernel)

private def box26397_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram73_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642))).map Grid.toRows)
private def box26397_10_gram75_run0 : Option (Grid 12) := box26397_10_gram75_run0Rows.map Grid.ofRows
private theorem box26397_10_gram75_run0_eq : (box26397_10_gram73_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642)) = box26397_10_gram75_run0 := by decide +kernel

private theorem box26397_10_gram75_run : box26397_10_gram73_right.bind (run row26397Orientation.signs 10 0x4072704270323240329090629042967492747642) = box26397_10_gram75_run0 :=
  box26397_10_gram75_run0_eq

def box26397_10_gram75 : Tree 12 := .close 10 0x4072704270323240329090629042967492747642
private theorem box26397_10_gram75_checked : box26397_10_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram75_run (by decide +kernel)

def box26397_10_gram73 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box26397_10_gram74 box26397_10_gram75
private theorem box26397_10_gram73_checked : box26397_10_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram73_run box26397_10_gram73_left_eq box26397_10_gram73_right_eq box26397_10_gram74_checked box26397_10_gram75_checked

def box26397_10_gram65 : Tree 12 := .split 0 0x0 2 4 (-65488489776240) box26397_10_gram66 box26397_10_gram73
private theorem box26397_10_gram65_checked : box26397_10_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram65_run box26397_10_gram65_left_eq box26397_10_gram65_right_eq box26397_10_gram66_checked box26397_10_gram73_checked

private theorem box26397_10_gram76_run : box26397_10_gram64_right.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram64_right :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram64_right

private def box26397_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram64_right 0 0 2 4 (-65488489776240) false).map Grid.toRows)
private def box26397_10_gram76_left : Option (Grid 12) := box26397_10_gram76_leftRows.map Grid.ofRows
private theorem box26397_10_gram76_left_eq : splitChild? row26397Orientation.signs box26397_10_gram64_right 0 0 2 4 (-65488489776240) false = box26397_10_gram76_left := by decide +kernel

private def box26397_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram64_right 0 0 2 4 (-65488489776240) true).map Grid.toRows)
private def box26397_10_gram76_right : Option (Grid 12) := box26397_10_gram76_rightRows.map Grid.ofRows
private theorem box26397_10_gram76_right_eq : splitChild? row26397Orientation.signs box26397_10_gram64_right 0 0 2 4 (-65488489776240) true = box26397_10_gram76_right := by decide +kernel

private theorem box26397_10_gram77_run : box26397_10_gram76_left.bind (run row26397Orientation.signs 0 0x0) = box26397_10_gram76_left :=
  run_from_zero row26397Orientation.signs 0 box26397_10_gram76_left

private def box26397_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram76_left 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box26397_10_gram77_left : Option (Grid 12) := box26397_10_gram77_leftRows.map Grid.ofRows
private theorem box26397_10_gram77_left_eq : splitChild? row26397Orientation.signs box26397_10_gram76_left 0 0 4 7 (-47336463770566) false = box26397_10_gram77_left := by decide +kernel

private def box26397_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram76_left 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box26397_10_gram77_right : Option (Grid 12) := box26397_10_gram77_rightRows.map Grid.ofRows
private theorem box26397_10_gram77_right_eq : splitChild? row26397Orientation.signs box26397_10_gram76_left 0 0 4 7 (-47336463770566) true = box26397_10_gram77_right := by decide +kernel

private def box26397_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram77_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_10_gram78_run0 : Option (Grid 12) := box26397_10_gram78_run0Rows.map Grid.ofRows
private theorem box26397_10_gram78_run0_eq : (box26397_10_gram77_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_10_gram78_run0 := by decide +kernel

private theorem box26397_10_gram78_run : box26397_10_gram77_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_10_gram78_run0 :=
  box26397_10_gram78_run0_eq

private def box26397_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram78_run0 0 0 2 4 (-86029875232235) false).map Grid.toRows)
private def box26397_10_gram78_left : Option (Grid 12) := box26397_10_gram78_leftRows.map Grid.ofRows
private theorem box26397_10_gram78_left_eq : splitChild? row26397Orientation.signs box26397_10_gram78_run0 0 0 2 4 (-86029875232235) false = box26397_10_gram78_left := by decide +kernel

private def box26397_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram78_run0 0 0 2 4 (-86029875232235) true).map Grid.toRows)
private def box26397_10_gram78_right : Option (Grid 12) := box26397_10_gram78_rightRows.map Grid.ofRows
private theorem box26397_10_gram78_right_eq : splitChild? row26397Orientation.signs box26397_10_gram78_run0 0 0 2 4 (-86029875232235) true = box26397_10_gram78_right := by decide +kernel

private def box26397_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram78_left.bind (run row26397Orientation.signs 4 0x4097709490727042))).map Grid.toRows)
private def box26397_10_gram79_run0 : Option (Grid 12) := box26397_10_gram79_run0Rows.map Grid.ofRows
private theorem box26397_10_gram79_run0_eq : (box26397_10_gram78_left.bind (run row26397Orientation.signs 4 0x4097709490727042)) = box26397_10_gram79_run0 := by decide +kernel

private theorem box26397_10_gram79_run : box26397_10_gram78_left.bind (run row26397Orientation.signs 4 0x4097709490727042) = box26397_10_gram79_run0 :=
  box26397_10_gram79_run0_eq

def box26397_10_gram79 : Tree 12 := .close 4 0x4097709490727042
private theorem box26397_10_gram79_checked : box26397_10_gram79.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram79_run (by decide +kernel)

private def box26397_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram78_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_10_gram80_run0 : Option (Grid 12) := box26397_10_gram80_run0Rows.map Grid.ofRows
private theorem box26397_10_gram80_run0_eq : (box26397_10_gram78_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_10_gram80_run0 := by decide +kernel

private theorem box26397_10_gram80_run : box26397_10_gram78_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_10_gram80_run0 :=
  box26397_10_gram80_run0_eq

def box26397_10_gram80 : Tree 12 := .close 3 0x907490727042
private theorem box26397_10_gram80_checked : box26397_10_gram80.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram80_run (by decide +kernel)

def box26397_10_gram78 : Tree 12 := .split 1 0x9274 2 4 (-86029875232235) box26397_10_gram79 box26397_10_gram80
private theorem box26397_10_gram78_checked : box26397_10_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram78_run box26397_10_gram78_left_eq box26397_10_gram78_right_eq box26397_10_gram79_checked box26397_10_gram80_checked

private def box26397_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram77_right.bind (run row26397Orientation.signs 10 0x2174607476217140713075a9a793734076427042))).map Grid.toRows)
private def box26397_10_gram81_run0 : Option (Grid 12) := box26397_10_gram81_run0Rows.map Grid.ofRows
private theorem box26397_10_gram81_run0_eq : (box26397_10_gram77_right.bind (run row26397Orientation.signs 10 0x2174607476217140713075a9a793734076427042)) = box26397_10_gram81_run0 := by decide +kernel

private theorem box26397_10_gram81_run : box26397_10_gram77_right.bind (run row26397Orientation.signs 10 0x2174607476217140713075a9a793734076427042) = box26397_10_gram81_run0 :=
  box26397_10_gram81_run0_eq

private def box26397_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram81_run0 0 0 2 4 (-86029875232235) false).map Grid.toRows)
private def box26397_10_gram81_left : Option (Grid 12) := box26397_10_gram81_leftRows.map Grid.ofRows
private theorem box26397_10_gram81_left_eq : splitChild? row26397Orientation.signs box26397_10_gram81_run0 0 0 2 4 (-86029875232235) false = box26397_10_gram81_left := by decide +kernel

private def box26397_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_10_gram81_run0 0 0 2 4 (-86029875232235) true).map Grid.toRows)
private def box26397_10_gram81_right : Option (Grid 12) := box26397_10_gram81_rightRows.map Grid.ofRows
private theorem box26397_10_gram81_right_eq : splitChild? row26397Orientation.signs box26397_10_gram81_run0 0 0 2 4 (-86029875232235) true = box26397_10_gram81_right := by decide +kernel

private def box26397_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram81_left.bind (run row26397Orientation.signs 23 0xb75475b3756365b1b781b471547173417531b3406340714071b8b187b476b176b0766174b0747642714270426042))).map Grid.toRows)
private def box26397_10_gram82_run0 : Option (Grid 12) := box26397_10_gram82_run0Rows.map Grid.ofRows
private theorem box26397_10_gram82_run0_eq : (box26397_10_gram81_left.bind (run row26397Orientation.signs 23 0xb75475b3756365b1b781b471547173417531b3406340714071b8b187b476b176b0766174b0747642714270426042)) = box26397_10_gram82_run0 := by decide +kernel

private theorem box26397_10_gram82_run : box26397_10_gram81_left.bind (run row26397Orientation.signs 23 0xb75475b3756365b1b781b471547173417531b3406340714071b8b187b476b176b0766174b0747642714270426042) = box26397_10_gram82_run0 :=
  box26397_10_gram82_run0_eq

def box26397_10_gram82 : Tree 12 := .close 23 0xb75475b3756365b1b781b471547173417531b3406340714071b8b187b476b176b0766174b0747642714270426042
private theorem box26397_10_gram82_checked : box26397_10_gram82.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram81_left = true :=
  Tree.checkToFrom_close_eq box26397_10_gram82_run (by decide +kernel)

private def box26397_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram81_right.bind (run row26397Orientation.signs 3 0x312032412140))).map Grid.toRows)
private def box26397_10_gram83_run0 : Option (Grid 12) := box26397_10_gram83_run0Rows.map Grid.ofRows
private theorem box26397_10_gram83_run0_eq : (box26397_10_gram81_right.bind (run row26397Orientation.signs 3 0x312032412140)) = box26397_10_gram83_run0 := by decide +kernel

private theorem box26397_10_gram83_run : box26397_10_gram81_right.bind (run row26397Orientation.signs 3 0x312032412140) = box26397_10_gram83_run0 :=
  box26397_10_gram83_run0_eq

def box26397_10_gram83 : Tree 12 := .close 3 0x312032412140
private theorem box26397_10_gram83_checked : box26397_10_gram83.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram83_run (by decide +kernel)

def box26397_10_gram81 : Tree 12 := .split 10 0x2174607476217140713075a9a793734076427042 2 4 (-86029875232235) box26397_10_gram82 box26397_10_gram83
private theorem box26397_10_gram81_checked : box26397_10_gram81.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram77_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram81_run box26397_10_gram81_left_eq box26397_10_gram81_right_eq box26397_10_gram82_checked box26397_10_gram83_checked

def box26397_10_gram77 : Tree 12 := .split 0 0x0 4 7 (-47336463770566) box26397_10_gram78 box26397_10_gram81
private theorem box26397_10_gram77_checked : box26397_10_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram76_left = true :=
  Tree.checkToFrom_split_eq box26397_10_gram77_run box26397_10_gram77_left_eq box26397_10_gram77_right_eq box26397_10_gram78_checked box26397_10_gram81_checked

private def box26397_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram76_right.bind (run row26397Orientation.signs 32 0xa097a087a7b5ba73a04390727042703292414231b3217321a470a7407540324021404230321075a9a087a7849174217450748073a4538471547173417041753184703270734071407130732080b79274b0747042))).map Grid.toRows)
private def box26397_10_gram84_run0 : Option (Grid 12) := box26397_10_gram84_run0Rows.map Grid.ofRows
private theorem box26397_10_gram84_run0_eq : (box26397_10_gram76_right.bind (run row26397Orientation.signs 32 0xa097a087a7b5ba73a04390727042703292414231b3217321a470a7407540324021404230321075a9a087a7849174217450748073a4538471547173417041753184703270734071407130732080b79274b0747042)) = box26397_10_gram84_run0 := by decide +kernel

private def box26397_10_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_10_gram84_run0.bind (run row26397Orientation.signs 10 0xa097a087a7b5ba73a04390727042703292414231))).map Grid.toRows)
private def box26397_10_gram84_run32 : Option (Grid 12) := box26397_10_gram84_run32Rows.map Grid.ofRows
private theorem box26397_10_gram84_run32_eq : (box26397_10_gram84_run0.bind (run row26397Orientation.signs 10 0xa097a087a7b5ba73a04390727042703292414231)) = box26397_10_gram84_run32 := by decide +kernel

private theorem box26397_10_gram84_run : box26397_10_gram76_right.bind (run row26397Orientation.signs 42 0xa097a087a7b5ba73a04390727042703292414231b3217321a470a7407540324021404230321075a9a087a7849174217450748073a4538471547173417041753184703270734071407130732080b79274b0747042) = box26397_10_gram84_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0xa097a087a7b5ba73a04390727042703292414231b3217321a470a7407540324021404230321075a9a087a7849174217450748073a4538471547173417041753184703270734071407130732080b79274b0747042 box26397_10_gram84_run0_eq (box26397_10_gram84_run32_eq)

def box26397_10_gram84 : Tree 12 := .close 42 0xa097a087a7b5ba73a04390727042703292414231b3217321a470a7407540324021404230321075a9a087a7849174217450748073a4538471547173417041753184703270734071407130732080b79274b0747042
private theorem box26397_10_gram84_checked : box26397_10_gram84.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box26397_10_gram84_run (by decide +kernel)

def box26397_10_gram76 : Tree 12 := .split 0 0x0 2 4 (-65488489776240) box26397_10_gram77 box26397_10_gram84
private theorem box26397_10_gram76_checked : box26397_10_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram76_run box26397_10_gram76_left_eq box26397_10_gram76_right_eq box26397_10_gram77_checked box26397_10_gram84_checked

def box26397_10_gram64 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box26397_10_gram65 box26397_10_gram76
theorem box26397_10_gram64_checked : box26397_10_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram64_run box26397_10_gram64_left_eq box26397_10_gram64_right_eq box26397_10_gram65_checked box26397_10_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box13.Bounds

/-! # Gram checks for row 17501 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram0_right.bind (run row17501Orientation.signs 1 0x5396))).map Grid.toRows)
private def box17501_13_gram32_run0 : Option (Grid 12) := box17501_13_gram32_run0Rows.map Grid.ofRows
private theorem box17501_13_gram32_run0_eq : (box17501_13_gram0_right.bind (run row17501Orientation.signs 1 0x5396)) = box17501_13_gram32_run0 := by decide +kernel

private theorem box17501_13_gram32_run : box17501_13_gram0_right.bind (run row17501Orientation.signs 1 0x5396) = box17501_13_gram32_run0 :=
  box17501_13_gram32_run0_eq

private def box17501_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram32_run0 0 0 2 3 (86180356310133) false).map Grid.toRows)
private def box17501_13_gram32_left : Option (Grid 12) := box17501_13_gram32_leftRows.map Grid.ofRows
private theorem box17501_13_gram32_left_eq : splitChild? row17501Orientation.signs box17501_13_gram32_run0 0 0 2 3 (86180356310133) false = box17501_13_gram32_left := by decide +kernel

private def box17501_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram32_run0 0 0 2 3 (86180356310133) true).map Grid.toRows)
private def box17501_13_gram32_right : Option (Grid 12) := box17501_13_gram32_rightRows.map Grid.ofRows
private theorem box17501_13_gram32_right_eq : splitChild? row17501Orientation.signs box17501_13_gram32_run0 0 0 2 3 (86180356310133) true = box17501_13_gram32_right := by decide +kernel

private def box17501_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram32_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_13_gram33_run0 : Option (Grid 12) := box17501_13_gram33_run0Rows.map Grid.ofRows
private theorem box17501_13_gram33_run0_eq : (box17501_13_gram32_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_13_gram33_run0 := by decide +kernel

private theorem box17501_13_gram33_run : box17501_13_gram32_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_13_gram33_run0 :=
  box17501_13_gram33_run0_eq

private def box17501_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram33_run0 0 0 3 6 (-73001715535640) false).map Grid.toRows)
private def box17501_13_gram33_left : Option (Grid 12) := box17501_13_gram33_leftRows.map Grid.ofRows
private theorem box17501_13_gram33_left_eq : splitChild? row17501Orientation.signs box17501_13_gram33_run0 0 0 3 6 (-73001715535640) false = box17501_13_gram33_left := by decide +kernel

private def box17501_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram33_run0 0 0 3 6 (-73001715535640) true).map Grid.toRows)
private def box17501_13_gram33_right : Option (Grid 12) := box17501_13_gram33_rightRows.map Grid.ofRows
private theorem box17501_13_gram33_right_eq : splitChild? row17501Orientation.signs box17501_13_gram33_run0 0 0 3 6 (-73001715535640) true = box17501_13_gram33_right := by decide +kernel

private theorem box17501_13_gram34_run : box17501_13_gram33_left.bind (run row17501Orientation.signs 0 0x0) = box17501_13_gram33_left :=
  run_from_zero row17501Orientation.signs 0 box17501_13_gram33_left

private def box17501_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram33_left 0 0 2 3 (56931324206230) false).map Grid.toRows)
private def box17501_13_gram34_left : Option (Grid 12) := box17501_13_gram34_leftRows.map Grid.ofRows
private theorem box17501_13_gram34_left_eq : splitChild? row17501Orientation.signs box17501_13_gram33_left 0 0 2 3 (56931324206230) false = box17501_13_gram34_left := by decide +kernel

private def box17501_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram33_left 0 0 2 3 (56931324206230) true).map Grid.toRows)
private def box17501_13_gram34_right : Option (Grid 12) := box17501_13_gram34_rightRows.map Grid.ofRows
private theorem box17501_13_gram34_right_eq : splitChild? row17501Orientation.signs box17501_13_gram33_left 0 0 2 3 (56931324206230) true = box17501_13_gram34_right := by decide +kernel

private def box17501_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram34_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_13_gram35_run0 : Option (Grid 12) := box17501_13_gram35_run0Rows.map Grid.ofRows
private theorem box17501_13_gram35_run0_eq : (box17501_13_gram34_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_13_gram35_run0 := by decide +kernel

private theorem box17501_13_gram35_run : box17501_13_gram34_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_13_gram35_run0 :=
  box17501_13_gram35_run0_eq

private def box17501_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram35_run0 0 0 3 6 (-95661427252296) false).map Grid.toRows)
private def box17501_13_gram35_left : Option (Grid 12) := box17501_13_gram35_leftRows.map Grid.ofRows
private theorem box17501_13_gram35_left_eq : splitChild? row17501Orientation.signs box17501_13_gram35_run0 0 0 3 6 (-95661427252296) false = box17501_13_gram35_left := by decide +kernel

private def box17501_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram35_run0 0 0 3 6 (-95661427252296) true).map Grid.toRows)
private def box17501_13_gram35_right : Option (Grid 12) := box17501_13_gram35_rightRows.map Grid.ofRows
private theorem box17501_13_gram35_right_eq : splitChild? row17501Orientation.signs box17501_13_gram35_run0 0 0 3 6 (-95661427252296) true = box17501_13_gram35_right := by decide +kernel

private def box17501_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram35_left.bind (run row17501Orientation.signs 8 0x61939180803282969263809692839863))).map Grid.toRows)
private def box17501_13_gram36_run0 : Option (Grid 12) := box17501_13_gram36_run0Rows.map Grid.ofRows
private theorem box17501_13_gram36_run0_eq : (box17501_13_gram35_left.bind (run row17501Orientation.signs 8 0x61939180803282969263809692839863)) = box17501_13_gram36_run0 := by decide +kernel

private theorem box17501_13_gram36_run : box17501_13_gram35_left.bind (run row17501Orientation.signs 8 0x61939180803282969263809692839863) = box17501_13_gram36_run0 :=
  box17501_13_gram36_run0_eq

private def box17501_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram36_run0 0 0 2 3 (42306808154279) false).map Grid.toRows)
private def box17501_13_gram36_left : Option (Grid 12) := box17501_13_gram36_leftRows.map Grid.ofRows
private theorem box17501_13_gram36_left_eq : splitChild? row17501Orientation.signs box17501_13_gram36_run0 0 0 2 3 (42306808154279) false = box17501_13_gram36_left := by decide +kernel

private def box17501_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_13_gram36_run0 0 0 2 3 (42306808154279) true).map Grid.toRows)
private def box17501_13_gram36_right : Option (Grid 12) := box17501_13_gram36_rightRows.map Grid.ofRows
private theorem box17501_13_gram36_right_eq : splitChild? row17501Orientation.signs box17501_13_gram36_run0 0 0 2 3 (42306808154279) true = box17501_13_gram36_right := by decide +kernel

private def box17501_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram36_left.bind (run row17501Orientation.signs 24 0x106360426132403161544362645242656452643242656452643243214253432151324381536251626152813221305320))).map Grid.toRows)
private def box17501_13_gram37_run0 : Option (Grid 12) := box17501_13_gram37_run0Rows.map Grid.ofRows
private theorem box17501_13_gram37_run0_eq : (box17501_13_gram36_left.bind (run row17501Orientation.signs 24 0x106360426132403161544362645242656452643242656452643243214253432151324381536251626152813221305320)) = box17501_13_gram37_run0 := by decide +kernel

private theorem box17501_13_gram37_run : box17501_13_gram36_left.bind (run row17501Orientation.signs 24 0x106360426132403161544362645242656452643242656452643243214253432151324381536251626152813221305320) = box17501_13_gram37_run0 :=
  box17501_13_gram37_run0_eq

def box17501_13_gram37 : Tree 12 := .close 24 0x106360426132403161544362645242656452643242656452643243214253432151324381536251626152813221305320
private theorem box17501_13_gram37_checked : box17501_13_gram37.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box17501_13_gram37_run (by decide +kernel)

private def box17501_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram36_right.bind (run row17501Orientation.signs 5 0x10636130612061322130))).map Grid.toRows)
private def box17501_13_gram38_run0 : Option (Grid 12) := box17501_13_gram38_run0Rows.map Grid.ofRows
private theorem box17501_13_gram38_run0_eq : (box17501_13_gram36_right.bind (run row17501Orientation.signs 5 0x10636130612061322130)) = box17501_13_gram38_run0 := by decide +kernel

private theorem box17501_13_gram38_run : box17501_13_gram36_right.bind (run row17501Orientation.signs 5 0x10636130612061322130) = box17501_13_gram38_run0 :=
  box17501_13_gram38_run0_eq

def box17501_13_gram38 : Tree 12 := .close 5 0x10636130612061322130
private theorem box17501_13_gram38_checked : box17501_13_gram38.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram38_run (by decide +kernel)

def box17501_13_gram36 : Tree 12 := .split 8 0x61939180803282969263809692839863 2 3 (42306808154279) box17501_13_gram37 box17501_13_gram38
private theorem box17501_13_gram36_checked : box17501_13_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram36_run box17501_13_gram36_left_eq box17501_13_gram36_right_eq box17501_13_gram37_checked box17501_13_gram38_checked

private def box17501_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_13_gram39_run0 : Option (Grid 12) := box17501_13_gram39_run0Rows.map Grid.ofRows
private theorem box17501_13_gram39_run0_eq : (box17501_13_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_13_gram39_run0 := by decide +kernel

private theorem box17501_13_gram39_run : box17501_13_gram35_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_13_gram39_run0 :=
  box17501_13_gram39_run0_eq

def box17501_13_gram39 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_13_gram39_checked : box17501_13_gram39.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram39_run (by decide +kernel)

def box17501_13_gram35 : Tree 12 := .split 1 0x2130 3 6 (-95661427252296) box17501_13_gram36 box17501_13_gram39
private theorem box17501_13_gram35_checked : box17501_13_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram35_run box17501_13_gram35_left_eq box17501_13_gram35_right_eq box17501_13_gram36_checked box17501_13_gram39_checked

private def box17501_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_13_gram40_run0 : Option (Grid 12) := box17501_13_gram40_run0Rows.map Grid.ofRows
private theorem box17501_13_gram40_run0_eq : (box17501_13_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_13_gram40_run0 := by decide +kernel

private theorem box17501_13_gram40_run : box17501_13_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_13_gram40_run0 :=
  box17501_13_gram40_run0_eq

def box17501_13_gram40 : Tree 12 := .close 3 0x324143212130
private theorem box17501_13_gram40_checked : box17501_13_gram40.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram40_run (by decide +kernel)

def box17501_13_gram34 : Tree 12 := .split 0 0x0 2 3 (56931324206230) box17501_13_gram35 box17501_13_gram40
private theorem box17501_13_gram34_checked : box17501_13_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram34_run box17501_13_gram34_left_eq box17501_13_gram34_right_eq box17501_13_gram35_checked box17501_13_gram40_checked

private def box17501_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_13_gram41_run0 : Option (Grid 12) := box17501_13_gram41_run0Rows.map Grid.ofRows
private theorem box17501_13_gram41_run0_eq : (box17501_13_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_13_gram41_run0 := by decide +kernel

private theorem box17501_13_gram41_run : box17501_13_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_13_gram41_run0 :=
  box17501_13_gram41_run0_eq

def box17501_13_gram41 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_13_gram41_checked : box17501_13_gram41.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram41_run (by decide +kernel)

def box17501_13_gram33 : Tree 12 := .split 1 0x2130 3 6 (-73001715535640) box17501_13_gram34 box17501_13_gram41
private theorem box17501_13_gram33_checked : box17501_13_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box17501_13_gram33_run box17501_13_gram33_left_eq box17501_13_gram33_right_eq box17501_13_gram34_checked box17501_13_gram41_checked

private def box17501_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_13_gram32_right.bind (run row17501Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box17501_13_gram42_run0 : Option (Grid 12) := box17501_13_gram42_run0Rows.map Grid.ofRows
private theorem box17501_13_gram42_run0_eq : (box17501_13_gram32_right.bind (run row17501Orientation.signs 2 0x32412130)) = box17501_13_gram42_run0 := by decide +kernel

private theorem box17501_13_gram42_run : box17501_13_gram32_right.bind (run row17501Orientation.signs 2 0x32412130) = box17501_13_gram42_run0 :=
  box17501_13_gram42_run0_eq

def box17501_13_gram42 : Tree 12 := .close 2 0x32412130
private theorem box17501_13_gram42_checked : box17501_13_gram42.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box17501_13_gram42_run (by decide +kernel)

def box17501_13_gram32 : Tree 12 := .split 1 0x5396 2 3 (86180356310133) box17501_13_gram33 box17501_13_gram42
theorem box17501_13_gram32_checked : box17501_13_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_13_gram32_run box17501_13_gram32_left_eq box17501_13_gram32_right_eq box17501_13_gram33_checked box17501_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

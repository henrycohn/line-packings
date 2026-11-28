module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box14.Bounds

/-! # Gram checks for row 26369 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_14_gram28_run : box26369_14_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram0_right

private def box26369_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram0_right 0 0 4 7 (-119053892000608) false).map Grid.toRows)
private def box26369_14_gram28_left : Option (Grid 12) := box26369_14_gram28_leftRows.map Grid.ofRows
private theorem box26369_14_gram28_left_eq : splitChild? row26369Orientation.signs box26369_14_gram0_right 0 0 4 7 (-119053892000608) false = box26369_14_gram28_left := by decide +kernel

private def box26369_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram0_right 0 0 4 7 (-119053892000608) true).map Grid.toRows)
private def box26369_14_gram28_right : Option (Grid 12) := box26369_14_gram28_rightRows.map Grid.ofRows
private theorem box26369_14_gram28_right_eq : splitChild? row26369Orientation.signs box26369_14_gram0_right 0 0 4 7 (-119053892000608) true = box26369_14_gram28_right := by decide +kernel

private theorem box26369_14_gram29_run : box26369_14_gram28_left.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram28_left :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram28_left

private def box26369_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram28_left 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box26369_14_gram29_left : Option (Grid 12) := box26369_14_gram29_leftRows.map Grid.ofRows
private theorem box26369_14_gram29_left_eq : splitChild? row26369Orientation.signs box26369_14_gram28_left 0 0 0 7 (164191656871557) false = box26369_14_gram29_left := by decide +kernel

private def box26369_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram28_left 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box26369_14_gram29_right : Option (Grid 12) := box26369_14_gram29_rightRows.map Grid.ofRows
private theorem box26369_14_gram29_right_eq : splitChild? row26369Orientation.signs box26369_14_gram28_left 0 0 0 7 (164191656871557) true = box26369_14_gram29_right := by decide +kernel

private theorem box26369_14_gram30_run : box26369_14_gram29_left.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram29_left :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram29_left

private def box26369_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram29_left 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box26369_14_gram30_left : Option (Grid 12) := box26369_14_gram30_leftRows.map Grid.ofRows
private theorem box26369_14_gram30_left_eq : splitChild? row26369Orientation.signs box26369_14_gram29_left 0 0 4 7 (-164191656871557) false = box26369_14_gram30_left := by decide +kernel

private def box26369_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram29_left 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box26369_14_gram30_right : Option (Grid 12) := box26369_14_gram30_rightRows.map Grid.ofRows
private theorem box26369_14_gram30_right_eq : splitChild? row26369Orientation.signs box26369_14_gram29_left 0 0 4 7 (-164191656871557) true = box26369_14_gram30_right := by decide +kernel

private def box26369_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram30_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_14_gram31_run0 : Option (Grid 12) := box26369_14_gram31_run0Rows.map Grid.ofRows
private theorem box26369_14_gram31_run0_eq : (box26369_14_gram30_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_14_gram31_run0 := by decide +kernel

private theorem box26369_14_gram31_run : box26369_14_gram30_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_14_gram31_run0 :=
  box26369_14_gram31_run0_eq

def box26369_14_gram31 : Tree 12 := .close 1 0x8074
private theorem box26369_14_gram31_checked : box26369_14_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram31_run (by decide +kernel)

private theorem box26369_14_gram32_run : box26369_14_gram30_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram30_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram30_right

private def box26369_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram30_right 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box26369_14_gram32_left : Option (Grid 12) := box26369_14_gram32_leftRows.map Grid.ofRows
private theorem box26369_14_gram32_left_eq : splitChild? row26369Orientation.signs box26369_14_gram30_right 0 0 0 7 (141622774436082) false = box26369_14_gram32_left := by decide +kernel

private def box26369_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram30_right 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box26369_14_gram32_right : Option (Grid 12) := box26369_14_gram32_rightRows.map Grid.ofRows
private theorem box26369_14_gram32_right_eq : splitChild? row26369Orientation.signs box26369_14_gram30_right 0 0 0 7 (141622774436082) true = box26369_14_gram32_right := by decide +kernel

private def box26369_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram32_left.bind (run row26369Orientation.signs 15 0x607276949640907260727694927442319640213090838073427032707340))).map Grid.toRows)
private def box26369_14_gram33_run0 : Option (Grid 12) := box26369_14_gram33_run0Rows.map Grid.ofRows
private theorem box26369_14_gram33_run0_eq : (box26369_14_gram32_left.bind (run row26369Orientation.signs 15 0x607276949640907260727694927442319640213090838073427032707340)) = box26369_14_gram33_run0 := by decide +kernel

private theorem box26369_14_gram33_run : box26369_14_gram32_left.bind (run row26369Orientation.signs 15 0x607276949640907260727694927442319640213090838073427032707340) = box26369_14_gram33_run0 :=
  box26369_14_gram33_run0_eq

private def box26369_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram33_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box26369_14_gram33_left : Option (Grid 12) := box26369_14_gram33_leftRows.map Grid.ofRows
private theorem box26369_14_gram33_left_eq : splitChild? row26369Orientation.signs box26369_14_gram33_run0 0 0 4 7 (-141622774436083) false = box26369_14_gram33_left := by decide +kernel

private def box26369_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram33_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box26369_14_gram33_right : Option (Grid 12) := box26369_14_gram33_rightRows.map Grid.ofRows
private theorem box26369_14_gram33_right_eq : splitChild? row26369Orientation.signs box26369_14_gram33_run0 0 0 4 7 (-141622774436083) true = box26369_14_gram33_right := by decide +kernel

private def box26369_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640))).map Grid.toRows)
private def box26369_14_gram34_run0 : Option (Grid 12) := box26369_14_gram34_run0Rows.map Grid.ofRows
private theorem box26369_14_gram34_run0_eq : (box26369_14_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640)) = box26369_14_gram34_run0 := by decide +kernel

private theorem box26369_14_gram34_run : box26369_14_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640) = box26369_14_gram34_run0 :=
  box26369_14_gram34_run0_eq

def box26369_14_gram34 : Tree 12 := .close 4 0x9076967490747640
private theorem box26369_14_gram34_checked : box26369_14_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram34_run (by decide +kernel)

private def box26369_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram33_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_14_gram35_run0 : Option (Grid 12) := box26369_14_gram35_run0Rows.map Grid.ofRows
private theorem box26369_14_gram35_run0_eq : (box26369_14_gram33_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_14_gram35_run0 := by decide +kernel

private theorem box26369_14_gram35_run : box26369_14_gram33_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_14_gram35_run0 :=
  box26369_14_gram35_run0_eq

def box26369_14_gram35 : Tree 12 := .close 2 0x70949074
private theorem box26369_14_gram35_checked : box26369_14_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram35_run (by decide +kernel)

def box26369_14_gram33 : Tree 12 := .split 15 0x607276949640907260727694927442319640213090838073427032707340 4 7 (-141622774436083) box26369_14_gram34 box26369_14_gram35
private theorem box26369_14_gram33_checked : box26369_14_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram33_run box26369_14_gram33_left_eq box26369_14_gram33_right_eq box26369_14_gram34_checked box26369_14_gram35_checked

private def box26369_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram32_right.bind (run row26369Orientation.signs 28 0x809390728072829392738297927442a0a074a497a9329274a3624260634063106072a470a087a87676949640a38790838073427032707340))).map Grid.toRows)
private def box26369_14_gram36_run0 : Option (Grid 12) := box26369_14_gram36_run0Rows.map Grid.ofRows
private theorem box26369_14_gram36_run0_eq : (box26369_14_gram32_right.bind (run row26369Orientation.signs 28 0x809390728072829392738297927442a0a074a497a9329274a3624260634063106072a470a087a87676949640a38790838073427032707340)) = box26369_14_gram36_run0 := by decide +kernel

private theorem box26369_14_gram36_run : box26369_14_gram32_right.bind (run row26369Orientation.signs 28 0x809390728072829392738297927442a0a074a497a9329274a3624260634063106072a470a087a87676949640a38790838073427032707340) = box26369_14_gram36_run0 :=
  box26369_14_gram36_run0_eq

def box26369_14_gram36 : Tree 12 := .close 28 0x809390728072829392738297927442a0a074a497a9329274a3624260634063106072a470a087a87676949640a38790838073427032707340
private theorem box26369_14_gram36_checked : box26369_14_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram36_run (by decide +kernel)

def box26369_14_gram32 : Tree 12 := .split 0 0x0 0 7 (141622774436082) box26369_14_gram33 box26369_14_gram36
private theorem box26369_14_gram32_checked : box26369_14_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram32_run box26369_14_gram32_left_eq box26369_14_gram32_right_eq box26369_14_gram33_checked box26369_14_gram36_checked

def box26369_14_gram30 : Tree 12 := .split 0 0x0 4 7 (-164191656871557) box26369_14_gram31 box26369_14_gram32
private theorem box26369_14_gram30_checked : box26369_14_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram30_run box26369_14_gram30_left_eq box26369_14_gram30_right_eq box26369_14_gram31_checked box26369_14_gram32_checked

private def box26369_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram29_right.bind (run row26369Orientation.signs 29 0x76946072748171307620769473646072748163407130762073646072634076206072762060727620631060727694964090837481807471307320))).map Grid.toRows)
private def box26369_14_gram37_run0 : Option (Grid 12) := box26369_14_gram37_run0Rows.map Grid.ofRows
private theorem box26369_14_gram37_run0_eq : (box26369_14_gram29_right.bind (run row26369Orientation.signs 29 0x76946072748171307620769473646072748163407130762073646072634076206072762060727620631060727694964090837481807471307320)) = box26369_14_gram37_run0 := by decide +kernel

private theorem box26369_14_gram37_run : box26369_14_gram29_right.bind (run row26369Orientation.signs 29 0x76946072748171307620769473646072748163407130762073646072634076206072762060727620631060727694964090837481807471307320) = box26369_14_gram37_run0 :=
  box26369_14_gram37_run0_eq

private def box26369_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram37_run0 0 0 4 7 (-162847315624173) false).map Grid.toRows)
private def box26369_14_gram37_left : Option (Grid 12) := box26369_14_gram37_leftRows.map Grid.ofRows
private theorem box26369_14_gram37_left_eq : splitChild? row26369Orientation.signs box26369_14_gram37_run0 0 0 4 7 (-162847315624173) false = box26369_14_gram37_left := by decide +kernel

private def box26369_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram37_run0 0 0 4 7 (-162847315624173) true).map Grid.toRows)
private def box26369_14_gram37_right : Option (Grid 12) := box26369_14_gram37_rightRows.map Grid.ofRows
private theorem box26369_14_gram37_right_eq : splitChild? row26369Orientation.signs box26369_14_gram37_run0 0 0 4 7 (-162847315624173) true = box26369_14_gram37_right := by decide +kernel

private def box26369_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram37_left.bind (run row26369Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26369_14_gram38_run0 : Option (Grid 12) := box26369_14_gram38_run0Rows.map Grid.ofRows
private theorem box26369_14_gram38_run0_eq : (box26369_14_gram37_left.bind (run row26369Orientation.signs 1 0x7043)) = box26369_14_gram38_run0 := by decide +kernel

private theorem box26369_14_gram38_run : box26369_14_gram37_left.bind (run row26369Orientation.signs 1 0x7043) = box26369_14_gram38_run0 :=
  box26369_14_gram38_run0_eq

def box26369_14_gram38 : Tree 12 := .close 1 0x7043
private theorem box26369_14_gram38_checked : box26369_14_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram38_run (by decide +kernel)

private def box26369_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram37_right.bind (run row26369Orientation.signs 21 0x986486939683846386906340869776949674936490649683607270626340762086977694967460727620))).map Grid.toRows)
private def box26369_14_gram39_run0 : Option (Grid 12) := box26369_14_gram39_run0Rows.map Grid.ofRows
private theorem box26369_14_gram39_run0_eq : (box26369_14_gram37_right.bind (run row26369Orientation.signs 21 0x986486939683846386906340869776949674936490649683607270626340762086977694967460727620)) = box26369_14_gram39_run0 := by decide +kernel

private theorem box26369_14_gram39_run : box26369_14_gram37_right.bind (run row26369Orientation.signs 21 0x986486939683846386906340869776949674936490649683607270626340762086977694967460727620) = box26369_14_gram39_run0 :=
  box26369_14_gram39_run0_eq

def box26369_14_gram39 : Tree 12 := .close 21 0x986486939683846386906340869776949674936490649683607270626340762086977694967460727620
private theorem box26369_14_gram39_checked : box26369_14_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram39_run (by decide +kernel)

def box26369_14_gram37 : Tree 12 := .split 29 0x76946072748171307620769473646072748163407130762073646072634076206072762060727620631060727694964090837481807471307320 4 7 (-162847315624173) box26369_14_gram38 box26369_14_gram39
private theorem box26369_14_gram37_checked : box26369_14_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram37_run box26369_14_gram37_left_eq box26369_14_gram37_right_eq box26369_14_gram38_checked box26369_14_gram39_checked

def box26369_14_gram29 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box26369_14_gram30 box26369_14_gram37
private theorem box26369_14_gram29_checked : box26369_14_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram29_run box26369_14_gram29_left_eq box26369_14_gram29_right_eq box26369_14_gram30_checked box26369_14_gram37_checked

private theorem box26369_14_gram40_run : box26369_14_gram28_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram28_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram28_right

private def box26369_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram28_right 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box26369_14_gram40_left : Option (Grid 12) := box26369_14_gram40_leftRows.map Grid.ofRows
private theorem box26369_14_gram40_left_eq : splitChild? row26369Orientation.signs box26369_14_gram28_right 0 0 0 7 (164191656871557) false = box26369_14_gram40_left := by decide +kernel

private def box26369_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram28_right 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box26369_14_gram40_right : Option (Grid 12) := box26369_14_gram40_rightRows.map Grid.ofRows
private theorem box26369_14_gram40_right_eq : splitChild? row26369Orientation.signs box26369_14_gram28_right 0 0 0 7 (164191656871557) true = box26369_14_gram40_right := by decide +kernel

private def box26369_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram40_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_14_gram41_run0 : Option (Grid 12) := box26369_14_gram41_run0Rows.map Grid.ofRows
private theorem box26369_14_gram41_run0_eq : (box26369_14_gram40_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_14_gram41_run0 := by decide +kernel

private theorem box26369_14_gram41_run : box26369_14_gram40_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_14_gram41_run0 :=
  box26369_14_gram41_run0_eq

private def box26369_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram41_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box26369_14_gram41_left : Option (Grid 12) := box26369_14_gram41_leftRows.map Grid.ofRows
private theorem box26369_14_gram41_left_eq : splitChild? row26369Orientation.signs box26369_14_gram41_run0 0 0 4 7 (-73916127129659) false = box26369_14_gram41_left := by decide +kernel

private def box26369_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram41_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box26369_14_gram41_right : Option (Grid 12) := box26369_14_gram41_rightRows.map Grid.ofRows
private theorem box26369_14_gram41_right_eq : splitChild? row26369Orientation.signs box26369_14_gram41_run0 0 0 4 7 (-73916127129659) true = box26369_14_gram41_right := by decide +kernel

private def box26369_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram41_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_14_gram42_run0 : Option (Grid 12) := box26369_14_gram42_run0Rows.map Grid.ofRows
private theorem box26369_14_gram42_run0_eq : (box26369_14_gram41_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_14_gram42_run0 := by decide +kernel

private theorem box26369_14_gram42_run : box26369_14_gram41_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_14_gram42_run0 :=
  box26369_14_gram42_run0_eq

private def box26369_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram42_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box26369_14_gram42_left : Option (Grid 12) := box26369_14_gram42_leftRows.map Grid.ofRows
private theorem box26369_14_gram42_left_eq : splitChild? row26369Orientation.signs box26369_14_gram42_run0 0 0 0 7 (141622774436082) false = box26369_14_gram42_left := by decide +kernel

private def box26369_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram42_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box26369_14_gram42_right : Option (Grid 12) := box26369_14_gram42_rightRows.map Grid.ofRows
private theorem box26369_14_gram42_right_eq : splitChild? row26369Orientation.signs box26369_14_gram42_run0 0 0 0 7 (141622774436082) true = box26369_14_gram42_right := by decide +kernel

private theorem box26369_14_gram43_run : box26369_14_gram42_left.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram42_left :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram42_left

private def box26369_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram42_left 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram43_left : Option (Grid 12) := box26369_14_gram43_leftRows.map Grid.ofRows
private theorem box26369_14_gram43_left_eq : splitChild? row26369Orientation.signs box26369_14_gram42_left 0 0 4 7 (-96485009565134) false = box26369_14_gram43_left := by decide +kernel

private def box26369_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram42_left 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram43_right : Option (Grid 12) := box26369_14_gram43_rightRows.map Grid.ofRows
private theorem box26369_14_gram43_right_eq : splitChild? row26369Orientation.signs box26369_14_gram42_left 0 0 4 7 (-96485009565134) true = box26369_14_gram43_right := by decide +kernel

private def box26369_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram43_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340))).map Grid.toRows)
private def box26369_14_gram44_run0 : Option (Grid 12) := box26369_14_gram44_run0Rows.map Grid.ofRows
private theorem box26369_14_gram44_run0_eq : (box26369_14_gram43_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340)) = box26369_14_gram44_run0 := by decide +kernel

private theorem box26369_14_gram44_run : box26369_14_gram43_left.bind (run row26369Orientation.signs 9 0x709490749072928792748273427032707340) = box26369_14_gram44_run0 :=
  box26369_14_gram44_run0_eq

def box26369_14_gram44 : Tree 12 := .close 9 0x709490749072928792748273427032707340
private theorem box26369_14_gram44_checked : box26369_14_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram44_run (by decide +kernel)

private def box26369_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram43_right.bind (run row26369Orientation.signs 12 0x807484938093849093408097709490748093907292744270))).map Grid.toRows)
private def box26369_14_gram45_run0 : Option (Grid 12) := box26369_14_gram45_run0Rows.map Grid.ofRows
private theorem box26369_14_gram45_run0_eq : (box26369_14_gram43_right.bind (run row26369Orientation.signs 12 0x807484938093849093408097709490748093907292744270)) = box26369_14_gram45_run0 := by decide +kernel

private theorem box26369_14_gram45_run : box26369_14_gram43_right.bind (run row26369Orientation.signs 12 0x807484938093849093408097709490748093907292744270) = box26369_14_gram45_run0 :=
  box26369_14_gram45_run0_eq

def box26369_14_gram45 : Tree 12 := .close 12 0x807484938093849093408097709490748093907292744270
private theorem box26369_14_gram45_checked : box26369_14_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram45_run (by decide +kernel)

def box26369_14_gram43 : Tree 12 := .split 0 0x0 4 7 (-96485009565134) box26369_14_gram44 box26369_14_gram45
private theorem box26369_14_gram43_checked : box26369_14_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram43_run box26369_14_gram43_left_eq box26369_14_gram43_right_eq box26369_14_gram44_checked box26369_14_gram45_checked

private def box26369_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram42_right.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_14_gram46_run0 : Option (Grid 12) := box26369_14_gram46_run0Rows.map Grid.ofRows
private theorem box26369_14_gram46_run0_eq : (box26369_14_gram42_right.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_14_gram46_run0 := by decide +kernel

private theorem box26369_14_gram46_run : box26369_14_gram42_right.bind (run row26369Orientation.signs 2 0x71307340) = box26369_14_gram46_run0 :=
  box26369_14_gram46_run0_eq

private def box26369_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram46_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram46_left : Option (Grid 12) := box26369_14_gram46_leftRows.map Grid.ofRows
private theorem box26369_14_gram46_left_eq : splitChild? row26369Orientation.signs box26369_14_gram46_run0 0 0 4 7 (-96485009565134) false = box26369_14_gram46_left := by decide +kernel

private def box26369_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram46_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram46_right : Option (Grid 12) := box26369_14_gram46_rightRows.map Grid.ofRows
private theorem box26369_14_gram46_right_eq : splitChild? row26369Orientation.signs box26369_14_gram46_run0 0 0 4 7 (-96485009565134) true = box26369_14_gram46_right := by decide +kernel

private def box26369_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram46_left.bind (run row26369Orientation.signs 25 0xa9519140a9309130a387a187a07490749072a832a497a395a1959283a932a3879287a087a374927482734270327073407140))).map Grid.toRows)
private def box26369_14_gram47_run0 : Option (Grid 12) := box26369_14_gram47_run0Rows.map Grid.ofRows
private theorem box26369_14_gram47_run0_eq : (box26369_14_gram46_left.bind (run row26369Orientation.signs 25 0xa9519140a9309130a387a187a07490749072a832a497a395a1959283a932a3879287a087a374927482734270327073407140)) = box26369_14_gram47_run0 := by decide +kernel

private theorem box26369_14_gram47_run : box26369_14_gram46_left.bind (run row26369Orientation.signs 25 0xa9519140a9309130a387a187a07490749072a832a497a395a1959283a932a3879287a087a374927482734270327073407140) = box26369_14_gram47_run0 :=
  box26369_14_gram47_run0_eq

def box26369_14_gram47 : Tree 12 := .close 25 0xa9519140a9309130a387a187a07490749072a832a497a395a1959283a932a3879287a087a374927482734270327073407140
private theorem box26369_14_gram47_checked : box26369_14_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram47_run (by decide +kernel)

private def box26369_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram46_right.bind (run row26369Orientation.signs 32 0x84318490847081a79087a195719480938143a89084908470a9409130a497a087a07490748093a4739072a932a497a387a876a374927492838273807376214270327073407140))).map Grid.toRows)
private def box26369_14_gram48_run0 : Option (Grid 12) := box26369_14_gram48_run0Rows.map Grid.ofRows
private theorem box26369_14_gram48_run0_eq : (box26369_14_gram46_right.bind (run row26369Orientation.signs 32 0x84318490847081a79087a195719480938143a89084908470a9409130a497a087a07490748093a4739072a932a497a387a876a374927492838273807376214270327073407140)) = box26369_14_gram48_run0 := by decide +kernel

private def box26369_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram48_run0.bind (run row26369Orientation.signs 3 0x843184908470))).map Grid.toRows)
private def box26369_14_gram48_run32 : Option (Grid 12) := box26369_14_gram48_run32Rows.map Grid.ofRows
private theorem box26369_14_gram48_run32_eq : (box26369_14_gram48_run0.bind (run row26369Orientation.signs 3 0x843184908470)) = box26369_14_gram48_run32 := by decide +kernel

private theorem box26369_14_gram48_run : box26369_14_gram46_right.bind (run row26369Orientation.signs 35 0x84318490847081a79087a195719480938143a89084908470a9409130a497a087a07490748093a4739072a932a497a387a876a374927492838273807376214270327073407140) = box26369_14_gram48_run32 :=
  run_from_eq row26369Orientation.signs 32 3 0x84318490847081a79087a195719480938143a89084908470a9409130a497a087a07490748093a4739072a932a497a387a876a374927492838273807376214270327073407140 box26369_14_gram48_run0_eq (box26369_14_gram48_run32_eq)

def box26369_14_gram48 : Tree 12 := .close 35 0x84318490847081a79087a195719480938143a89084908470a9409130a497a087a07490748093a4739072a932a497a387a876a374927492838273807376214270327073407140
private theorem box26369_14_gram48_checked : box26369_14_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram48_run (by decide +kernel)

def box26369_14_gram46 : Tree 12 := .split 2 0x71307340 4 7 (-96485009565134) box26369_14_gram47 box26369_14_gram48
private theorem box26369_14_gram46_checked : box26369_14_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram46_run box26369_14_gram46_left_eq box26369_14_gram46_right_eq box26369_14_gram47_checked box26369_14_gram48_checked

def box26369_14_gram42 : Tree 12 := .split 1 0xa497 0 7 (141622774436082) box26369_14_gram43 box26369_14_gram46
private theorem box26369_14_gram42_checked : box26369_14_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram42_run box26369_14_gram42_left_eq box26369_14_gram42_right_eq box26369_14_gram43_checked box26369_14_gram46_checked

private theorem box26369_14_gram49_run : box26369_14_gram41_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram41_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram41_right

private def box26369_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram41_right 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box26369_14_gram49_left : Option (Grid 12) := box26369_14_gram49_leftRows.map Grid.ofRows
private theorem box26369_14_gram49_left_eq : splitChild? row26369Orientation.signs box26369_14_gram41_right 0 0 0 7 (141622774436082) false = box26369_14_gram49_left := by decide +kernel

private def box26369_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram41_right 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box26369_14_gram49_right : Option (Grid 12) := box26369_14_gram49_rightRows.map Grid.ofRows
private theorem box26369_14_gram49_right_eq : splitChild? row26369Orientation.signs box26369_14_gram41_right 0 0 0 7 (141622774436082) true = box26369_14_gram49_right := by decide +kernel

private def box26369_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram49_left.bind (run row26369Orientation.signs 5 0x90729274807342707340))).map Grid.toRows)
private def box26369_14_gram50_run0 : Option (Grid 12) := box26369_14_gram50_run0Rows.map Grid.ofRows
private theorem box26369_14_gram50_run0_eq : (box26369_14_gram49_left.bind (run row26369Orientation.signs 5 0x90729274807342707340)) = box26369_14_gram50_run0 := by decide +kernel

private theorem box26369_14_gram50_run : box26369_14_gram49_left.bind (run row26369Orientation.signs 5 0x90729274807342707340) = box26369_14_gram50_run0 :=
  box26369_14_gram50_run0_eq

private def box26369_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram50_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram50_left : Option (Grid 12) := box26369_14_gram50_leftRows.map Grid.ofRows
private theorem box26369_14_gram50_left_eq : splitChild? row26369Orientation.signs box26369_14_gram50_run0 0 0 4 7 (-51347244694185) false = box26369_14_gram50_left := by decide +kernel

private def box26369_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram50_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram50_right : Option (Grid 12) := box26369_14_gram50_rightRows.map Grid.ofRows
private theorem box26369_14_gram50_right_eq : splitChild? row26369Orientation.signs box26369_14_gram50_run0 0 0 4 7 (-51347244694185) true = box26369_14_gram50_right := by decide +kernel

private def box26369_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram50_left.bind (run row26369Orientation.signs 32 0xa195a953a982a182a951a821a321928021808270a195a37480938043a182a97084708270914091302130a497a387a087a876907480738043827176218470327073407140))).map Grid.toRows)
private def box26369_14_gram51_run0 : Option (Grid 12) := box26369_14_gram51_run0Rows.map Grid.ofRows
private theorem box26369_14_gram51_run0_eq : (box26369_14_gram50_left.bind (run row26369Orientation.signs 32 0xa195a953a982a182a951a821a321928021808270a195a37480938043a182a97084708270914091302130a497a387a087a876907480738043827176218470327073407140)) = box26369_14_gram51_run0 := by decide +kernel

private def box26369_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram51_run0.bind (run row26369Orientation.signs 2 0xa195a953))).map Grid.toRows)
private def box26369_14_gram51_run32 : Option (Grid 12) := box26369_14_gram51_run32Rows.map Grid.ofRows
private theorem box26369_14_gram51_run32_eq : (box26369_14_gram51_run0.bind (run row26369Orientation.signs 2 0xa195a953)) = box26369_14_gram51_run32 := by decide +kernel

private theorem box26369_14_gram51_run : box26369_14_gram50_left.bind (run row26369Orientation.signs 34 0xa195a953a982a182a951a821a321928021808270a195a37480938043a182a97084708270914091302130a497a387a087a876907480738043827176218470327073407140) = box26369_14_gram51_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0xa195a953a982a182a951a821a321928021808270a195a37480938043a182a97084708270914091302130a497a387a087a876907480738043827176218470327073407140 box26369_14_gram51_run0_eq (box26369_14_gram51_run32_eq)

def box26369_14_gram51 : Tree 12 := .close 34 0xa195a953a982a182a951a821a321928021808270a195a37480938043a182a97084708270914091302130a497a387a087a876907480738043827176218470327073407140
private theorem box26369_14_gram51_checked : box26369_14_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram51_run (by decide +kernel)

private def box26369_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram50_right.bind (run row26369Orientation.signs 32 0xa09890a780a7a097a093a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a982907284708270213092749174807382714270327073407140))).map Grid.toRows)
private def box26369_14_gram52_run0 : Option (Grid 12) := box26369_14_gram52_run0Rows.map Grid.ofRows
private theorem box26369_14_gram52_run0_eq : (box26369_14_gram50_right.bind (run row26369Orientation.signs 32 0xa09890a780a7a097a093a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a982907284708270213092749174807382714270327073407140)) = box26369_14_gram52_run0 := by decide +kernel

private def box26369_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram52_run0.bind (run row26369Orientation.signs 2 0xa09890a7))).map Grid.toRows)
private def box26369_14_gram52_run32 : Option (Grid 12) := box26369_14_gram52_run32Rows.map Grid.ofRows
private theorem box26369_14_gram52_run32_eq : (box26369_14_gram52_run0.bind (run row26369Orientation.signs 2 0xa09890a7)) = box26369_14_gram52_run32 := by decide +kernel

private theorem box26369_14_gram52_run : box26369_14_gram50_right.bind (run row26369Orientation.signs 34 0xa09890a780a7a097a093a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a982907284708270213092749174807382714270327073407140) = box26369_14_gram52_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0xa09890a780a7a097a093a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a982907284708270213092749174807382714270327073407140 box26369_14_gram52_run0_eq (box26369_14_gram52_run32_eq)

def box26369_14_gram52 : Tree 12 := .close 34 0xa09890a780a7a097a093a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a982907284708270213092749174807382714270327073407140
private theorem box26369_14_gram52_checked : box26369_14_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram52_run (by decide +kernel)

def box26369_14_gram50 : Tree 12 := .split 5 0x90729274807342707340 4 7 (-51347244694185) box26369_14_gram51 box26369_14_gram52
private theorem box26369_14_gram50_checked : box26369_14_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram50_run box26369_14_gram50_left_eq box26369_14_gram50_right_eq box26369_14_gram51_checked box26369_14_gram52_checked

private theorem box26369_14_gram53_run : box26369_14_gram49_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram49_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram49_right

private def box26369_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram49_right 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram53_left : Option (Grid 12) := box26369_14_gram53_leftRows.map Grid.ofRows
private theorem box26369_14_gram53_left_eq : splitChild? row26369Orientation.signs box26369_14_gram49_right 0 0 4 7 (-51347244694185) false = box26369_14_gram53_left := by decide +kernel

private def box26369_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram49_right 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram53_right : Option (Grid 12) := box26369_14_gram53_rightRows.map Grid.ofRows
private theorem box26369_14_gram53_right_eq : splitChild? row26369Orientation.signs box26369_14_gram49_right 0 0 4 7 (-51347244694185) true = box26369_14_gram53_right := by decide +kernel

private def box26369_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram53_left.bind (run row26369Orientation.signs 32 0xa187a1958143a982a8718271a951a821849092802180847082709140a187a19580939041a89091308097a07490748093a4739072a497a387a087a876927480737621427073407140))).map Grid.toRows)
private def box26369_14_gram54_run0 : Option (Grid 12) := box26369_14_gram54_run0Rows.map Grid.ofRows
private theorem box26369_14_gram54_run0_eq : (box26369_14_gram53_left.bind (run row26369Orientation.signs 32 0xa187a1958143a982a8718271a951a821849092802180847082709140a187a19580939041a89091308097a07490748093a4739072a497a387a087a876927480737621427073407140)) = box26369_14_gram54_run0 := by decide +kernel

private def box26369_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram54_run0.bind (run row26369Orientation.signs 4 0xa187a1958143a982))).map Grid.toRows)
private def box26369_14_gram54_run32 : Option (Grid 12) := box26369_14_gram54_run32Rows.map Grid.ofRows
private theorem box26369_14_gram54_run32_eq : (box26369_14_gram54_run0.bind (run row26369Orientation.signs 4 0xa187a1958143a982)) = box26369_14_gram54_run32 := by decide +kernel

private theorem box26369_14_gram54_run : box26369_14_gram53_left.bind (run row26369Orientation.signs 36 0xa187a1958143a982a8718271a951a821849092802180847082709140a187a19580939041a89091308097a07490748093a4739072a497a387a087a876927480737621427073407140) = box26369_14_gram54_run32 :=
  run_from_eq row26369Orientation.signs 32 4 0xa187a1958143a982a8718271a951a821849092802180847082709140a187a19580939041a89091308097a07490748093a4739072a497a387a087a876927480737621427073407140 box26369_14_gram54_run0_eq (box26369_14_gram54_run32_eq)

def box26369_14_gram54 : Tree 12 := .close 36 0xa187a1958143a982a8718271a951a821849092802180847082709140a187a19580939041a89091308097a07490748093a4739072a497a387a087a876927480737621427073407140
private theorem box26369_14_gram54_checked : box26369_14_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram54_run (by decide +kernel)

private def box26369_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram53_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a087a821a3212180a195a982827121809130a374a18290728270a4979274217490748043847142714270327073407140))).map Grid.toRows)
private def box26369_14_gram55_run0 : Option (Grid 12) := box26369_14_gram55_run0Rows.map Grid.ofRows
private theorem box26369_14_gram55_run0_eq : (box26369_14_gram53_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a087a821a3212180a195a982827121809130a374a18290728270a4979274217490748043847142714270327073407140)) = box26369_14_gram55_run0 := by decide +kernel

private theorem box26369_14_gram55_run : box26369_14_gram53_right.bind (run row26369Orientation.signs 30 0xa097a093a953a951a387a187a087a821a3212180a195a982827121809130a374a18290728270a4979274217490748043847142714270327073407140) = box26369_14_gram55_run0 :=
  box26369_14_gram55_run0_eq

def box26369_14_gram55 : Tree 12 := .close 30 0xa097a093a953a951a387a187a087a821a3212180a195a982827121809130a374a18290728270a4979274217490748043847142714270327073407140
private theorem box26369_14_gram55_checked : box26369_14_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram55_run (by decide +kernel)

def box26369_14_gram53 : Tree 12 := .split 0 0x0 4 7 (-51347244694185) box26369_14_gram54 box26369_14_gram55
private theorem box26369_14_gram53_checked : box26369_14_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram53_run box26369_14_gram53_left_eq box26369_14_gram53_right_eq box26369_14_gram54_checked box26369_14_gram55_checked

def box26369_14_gram49 : Tree 12 := .split 0 0x0 0 7 (141622774436082) box26369_14_gram50 box26369_14_gram53
private theorem box26369_14_gram49_checked : box26369_14_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram49_run box26369_14_gram49_left_eq box26369_14_gram49_right_eq box26369_14_gram50_checked box26369_14_gram53_checked

def box26369_14_gram41 : Tree 12 := .split 1 0x7130 4 7 (-73916127129659) box26369_14_gram42 box26369_14_gram49
private theorem box26369_14_gram41_checked : box26369_14_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram41_run box26369_14_gram41_left_eq box26369_14_gram41_right_eq box26369_14_gram42_checked box26369_14_gram49_checked

private theorem box26369_14_gram56_run : box26369_14_gram40_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram40_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram40_right

private def box26369_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram40_right 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box26369_14_gram56_left : Option (Grid 12) := box26369_14_gram56_leftRows.map Grid.ofRows
private theorem box26369_14_gram56_left_eq : splitChild? row26369Orientation.signs box26369_14_gram40_right 0 0 4 7 (-73916127129659) false = box26369_14_gram56_left := by decide +kernel

private def box26369_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram40_right 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box26369_14_gram56_right : Option (Grid 12) := box26369_14_gram56_rightRows.map Grid.ofRows
private theorem box26369_14_gram56_right_eq : splitChild? row26369Orientation.signs box26369_14_gram40_right 0 0 4 7 (-73916127129659) true = box26369_14_gram56_right := by decide +kernel

private def box26369_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram56_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_14_gram57_run0 : Option (Grid 12) := box26369_14_gram57_run0Rows.map Grid.ofRows
private theorem box26369_14_gram57_run0_eq : (box26369_14_gram56_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_14_gram57_run0 := by decide +kernel

private theorem box26369_14_gram57_run : box26369_14_gram56_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_14_gram57_run0 :=
  box26369_14_gram57_run0_eq

private def box26369_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram57_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box26369_14_gram57_left : Option (Grid 12) := box26369_14_gram57_leftRows.map Grid.ofRows
private theorem box26369_14_gram57_left_eq : splitChild? row26369Orientation.signs box26369_14_gram57_run0 0 0 0 7 (186760539307031) false = box26369_14_gram57_left := by decide +kernel

private def box26369_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram57_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box26369_14_gram57_right : Option (Grid 12) := box26369_14_gram57_rightRows.map Grid.ofRows
private theorem box26369_14_gram57_right_eq : splitChild? row26369Orientation.signs box26369_14_gram57_run0 0 0 0 7 (186760539307031) true = box26369_14_gram57_right := by decide +kernel

private def box26369_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram57_left.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_14_gram58_run0 : Option (Grid 12) := box26369_14_gram58_run0Rows.map Grid.ofRows
private theorem box26369_14_gram58_run0_eq : (box26369_14_gram57_left.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_14_gram58_run0 := by decide +kernel

private theorem box26369_14_gram58_run : box26369_14_gram57_left.bind (run row26369Orientation.signs 2 0x71307340) = box26369_14_gram58_run0 :=
  box26369_14_gram58_run0_eq

private def box26369_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram58_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram58_left : Option (Grid 12) := box26369_14_gram58_leftRows.map Grid.ofRows
private theorem box26369_14_gram58_left_eq : splitChild? row26369Orientation.signs box26369_14_gram58_run0 0 0 4 7 (-96485009565134) false = box26369_14_gram58_left := by decide +kernel

private def box26369_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram58_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram58_right : Option (Grid 12) := box26369_14_gram58_rightRows.map Grid.ofRows
private theorem box26369_14_gram58_right_eq : splitChild? row26369Orientation.signs box26369_14_gram58_run0 0 0 4 7 (-96485009565134) true = box26369_14_gram58_right := by decide +kernel

private def box26369_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram58_left.bind (run row26369Orientation.signs 23 0x95a3a953a932a387a395a932a832a395a37492749283a932423182702130a497a387a37492748073427032707340))).map Grid.toRows)
private def box26369_14_gram59_run0 : Option (Grid 12) := box26369_14_gram59_run0Rows.map Grid.ofRows
private theorem box26369_14_gram59_run0_eq : (box26369_14_gram58_left.bind (run row26369Orientation.signs 23 0x95a3a953a932a387a395a932a832a395a37492749283a932423182702130a497a387a37492748073427032707340)) = box26369_14_gram59_run0 := by decide +kernel

private theorem box26369_14_gram59_run : box26369_14_gram58_left.bind (run row26369Orientation.signs 23 0x95a3a953a932a387a395a932a832a395a37492749283a932423182702130a497a387a37492748073427032707340) = box26369_14_gram59_run0 :=
  box26369_14_gram59_run0_eq

def box26369_14_gram59 : Tree 12 := .close 23 0x95a3a953a932a387a395a932a832a395a37492749283a932423182702130a497a387a37492748073427032707340
private theorem box26369_14_gram59_checked : box26369_14_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram59_run (by decide +kernel)

private def box26369_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram58_right.bind (run row26369Orientation.signs 25 0x907490729231903191a5a932a387a187a832a395a374a932a4979274a93242312130a387a374928382734270327073407140))).map Grid.toRows)
private def box26369_14_gram60_run0 : Option (Grid 12) := box26369_14_gram60_run0Rows.map Grid.ofRows
private theorem box26369_14_gram60_run0_eq : (box26369_14_gram58_right.bind (run row26369Orientation.signs 25 0x907490729231903191a5a932a387a187a832a395a374a932a4979274a93242312130a387a374928382734270327073407140)) = box26369_14_gram60_run0 := by decide +kernel

private theorem box26369_14_gram60_run : box26369_14_gram58_right.bind (run row26369Orientation.signs 25 0x907490729231903191a5a932a387a187a832a395a374a932a4979274a93242312130a387a374928382734270327073407140) = box26369_14_gram60_run0 :=
  box26369_14_gram60_run0_eq

def box26369_14_gram60 : Tree 12 := .close 25 0x907490729231903191a5a932a387a187a832a395a374a932a4979274a93242312130a387a374928382734270327073407140
private theorem box26369_14_gram60_checked : box26369_14_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram60_run (by decide +kernel)

def box26369_14_gram58 : Tree 12 := .split 2 0x71307340 4 7 (-96485009565134) box26369_14_gram59 box26369_14_gram60
private theorem box26369_14_gram58_checked : box26369_14_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram58_run box26369_14_gram58_left_eq box26369_14_gram58_right_eq box26369_14_gram59_checked box26369_14_gram60_checked

private def box26369_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_14_gram61_run0 : Option (Grid 12) := box26369_14_gram61_run0Rows.map Grid.ofRows
private theorem box26369_14_gram61_run0_eq : (box26369_14_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_14_gram61_run0 := by decide +kernel

private theorem box26369_14_gram61_run : box26369_14_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_14_gram61_run0 :=
  box26369_14_gram61_run0_eq

private def box26369_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram61_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box26369_14_gram61_left : Option (Grid 12) := box26369_14_gram61_leftRows.map Grid.ofRows
private theorem box26369_14_gram61_left_eq : splitChild? row26369Orientation.signs box26369_14_gram61_run0 0 0 4 7 (-96485009565134) false = box26369_14_gram61_left := by decide +kernel

private def box26369_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram61_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box26369_14_gram61_right : Option (Grid 12) := box26369_14_gram61_rightRows.map Grid.ofRows
private theorem box26369_14_gram61_right_eq : splitChild? row26369Orientation.signs box26369_14_gram61_run0 0 0 4 7 (-96485009565134) true = box26369_14_gram61_right := by decide +kernel

private def box26369_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram61_left.bind (run row26369Orientation.signs 27 0xa043a497a387a395a074a932a840a4979274a074a932a471a4974297a387a087a876a374927480749283847182713270764073407140))).map Grid.toRows)
private def box26369_14_gram62_run0 : Option (Grid 12) := box26369_14_gram62_run0Rows.map Grid.ofRows
private theorem box26369_14_gram62_run0_eq : (box26369_14_gram61_left.bind (run row26369Orientation.signs 27 0xa043a497a387a395a074a932a840a4979274a074a932a471a4974297a387a087a876a374927480749283847182713270764073407140)) = box26369_14_gram62_run0 := by decide +kernel

private theorem box26369_14_gram62_run : box26369_14_gram61_left.bind (run row26369Orientation.signs 27 0xa043a497a387a395a074a932a840a4979274a074a932a471a4974297a387a087a876a374927480749283847182713270764073407140) = box26369_14_gram62_run0 :=
  box26369_14_gram62_run0_eq

def box26369_14_gram62 : Tree 12 := .close 27 0xa043a497a387a395a074a932a840a4979274a074a932a471a4974297a387a087a876a374927480749283847182713270764073407140
private theorem box26369_14_gram62_checked : box26369_14_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram62_run (by decide +kernel)

private def box26369_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram61_right.bind (run row26369Orientation.signs 32 0xa05350a1a051a140a430a497a395a07450a3a932a471a05132a0a497a387a187a087a395a074a982a832a387a395a374a982a4979283a982827121309283327073407140))).map Grid.toRows)
private def box26369_14_gram63_run0 : Option (Grid 12) := box26369_14_gram63_run0Rows.map Grid.ofRows
private theorem box26369_14_gram63_run0_eq : (box26369_14_gram61_right.bind (run row26369Orientation.signs 32 0xa05350a1a051a140a430a497a395a07450a3a932a471a05132a0a497a387a187a087a395a074a982a832a387a395a374a982a4979283a982827121309283327073407140)) = box26369_14_gram63_run0 := by decide +kernel

private def box26369_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram63_run0.bind (run row26369Orientation.signs 2 0xa05350a1))).map Grid.toRows)
private def box26369_14_gram63_run32 : Option (Grid 12) := box26369_14_gram63_run32Rows.map Grid.ofRows
private theorem box26369_14_gram63_run32_eq : (box26369_14_gram63_run0.bind (run row26369Orientation.signs 2 0xa05350a1)) = box26369_14_gram63_run32 := by decide +kernel

private theorem box26369_14_gram63_run : box26369_14_gram61_right.bind (run row26369Orientation.signs 34 0xa05350a1a051a140a430a497a395a07450a3a932a471a05132a0a497a387a187a087a395a074a982a832a387a395a374a982a4979283a982827121309283327073407140) = box26369_14_gram63_run32 :=
  run_from_eq row26369Orientation.signs 32 2 0xa05350a1a051a140a430a497a395a07450a3a932a471a05132a0a497a387a187a087a395a074a982a832a387a395a374a982a4979283a982827121309283327073407140 box26369_14_gram63_run0_eq (box26369_14_gram63_run32_eq)

def box26369_14_gram63 : Tree 12 := .close 34 0xa05350a1a051a140a430a497a395a07450a3a932a471a05132a0a497a387a187a087a395a074a982a832a387a395a374a982a4979283a982827121309283327073407140
private theorem box26369_14_gram63_checked : box26369_14_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram63_run (by decide +kernel)

def box26369_14_gram61 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-96485009565134) box26369_14_gram62 box26369_14_gram63
private theorem box26369_14_gram61_checked : box26369_14_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram61_run box26369_14_gram61_left_eq box26369_14_gram61_right_eq box26369_14_gram62_checked box26369_14_gram63_checked

def box26369_14_gram57 : Tree 12 := .split 1 0xa497 0 7 (186760539307031) box26369_14_gram58 box26369_14_gram61
private theorem box26369_14_gram57_checked : box26369_14_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram57_run box26369_14_gram57_left_eq box26369_14_gram57_right_eq box26369_14_gram58_checked box26369_14_gram61_checked

private theorem box26369_14_gram64_run : box26369_14_gram56_right.bind (run row26369Orientation.signs 0 0x0) = box26369_14_gram56_right :=
  run_from_zero row26369Orientation.signs 0 box26369_14_gram56_right

private def box26369_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram56_right 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box26369_14_gram64_left : Option (Grid 12) := box26369_14_gram64_leftRows.map Grid.ofRows
private theorem box26369_14_gram64_left_eq : splitChild? row26369Orientation.signs box26369_14_gram56_right 0 0 0 7 (186760539307031) false = box26369_14_gram64_left := by decide +kernel

private def box26369_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram56_right 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box26369_14_gram64_right : Option (Grid 12) := box26369_14_gram64_rightRows.map Grid.ofRows
private theorem box26369_14_gram64_right_eq : splitChild? row26369Orientation.signs box26369_14_gram56_right 0 0 0 7 (186760539307031) true = box26369_14_gram64_right := by decide +kernel

private def box26369_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram64_left.bind (run row26369Orientation.signs 4 0x7341327071407130))).map Grid.toRows)
private def box26369_14_gram65_run0 : Option (Grid 12) := box26369_14_gram65_run0Rows.map Grid.ofRows
private theorem box26369_14_gram65_run0_eq : (box26369_14_gram64_left.bind (run row26369Orientation.signs 4 0x7341327071407130)) = box26369_14_gram65_run0 := by decide +kernel

private theorem box26369_14_gram65_run : box26369_14_gram64_left.bind (run row26369Orientation.signs 4 0x7341327071407130) = box26369_14_gram65_run0 :=
  box26369_14_gram65_run0_eq

private def box26369_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram65_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram65_left : Option (Grid 12) := box26369_14_gram65_leftRows.map Grid.ofRows
private theorem box26369_14_gram65_left_eq : splitChild? row26369Orientation.signs box26369_14_gram65_run0 0 0 4 7 (-51347244694185) false = box26369_14_gram65_left := by decide +kernel

private def box26369_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram65_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram65_right : Option (Grid 12) := box26369_14_gram65_rightRows.map Grid.ofRows
private theorem box26369_14_gram65_right_eq : splitChild? row26369Orientation.signs box26369_14_gram65_run0 0 0 4 7 (-51347244694185) true = box26369_14_gram65_right := by decide +kernel

private def box26369_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram65_left.bind (run row26369Orientation.signs 29 0x7194917491a5a932a387a187a832a395a932a387a832a374a497a932a387a832a374a4979283a93282712140a3879274a3724270327073407140))).map Grid.toRows)
private def box26369_14_gram66_run0 : Option (Grid 12) := box26369_14_gram66_run0Rows.map Grid.ofRows
private theorem box26369_14_gram66_run0_eq : (box26369_14_gram65_left.bind (run row26369Orientation.signs 29 0x7194917491a5a932a387a187a832a395a932a387a832a374a497a932a387a832a374a4979283a93282712140a3879274a3724270327073407140)) = box26369_14_gram66_run0 := by decide +kernel

private theorem box26369_14_gram66_run : box26369_14_gram65_left.bind (run row26369Orientation.signs 29 0x7194917491a5a932a387a187a832a395a932a387a832a374a497a932a387a832a374a4979283a93282712140a3879274a3724270327073407140) = box26369_14_gram66_run0 :=
  box26369_14_gram66_run0_eq

def box26369_14_gram66 : Tree 12 := .close 29 0x7194917491a5a932a387a187a832a395a932a387a832a374a497a932a387a832a374a4979283a93282712140a3879274a3724270327073407140
private theorem box26369_14_gram66_checked : box26369_14_gram66.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram66_run (by decide +kernel)

private def box26369_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram65_right.bind (run row26369Orientation.signs 32 0xa097a093a953a951a08791a5a395a195a982a8329130a387a187a832a395a374a9829072827121808270a497a3879274217490748043807284714271427073407140))).map Grid.toRows)
private def box26369_14_gram67_run0 : Option (Grid 12) := box26369_14_gram67_run0Rows.map Grid.ofRows
private theorem box26369_14_gram67_run0_eq : (box26369_14_gram65_right.bind (run row26369Orientation.signs 32 0xa097a093a953a951a08791a5a395a195a982a8329130a387a187a832a395a374a9829072827121808270a497a3879274217490748043807284714271427073407140)) = box26369_14_gram67_run0 := by decide +kernel

private def box26369_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram67_run0.bind (run row26369Orientation.signs 1 0xa097))).map Grid.toRows)
private def box26369_14_gram67_run32 : Option (Grid 12) := box26369_14_gram67_run32Rows.map Grid.ofRows
private theorem box26369_14_gram67_run32_eq : (box26369_14_gram67_run0.bind (run row26369Orientation.signs 1 0xa097)) = box26369_14_gram67_run32 := by decide +kernel

private theorem box26369_14_gram67_run : box26369_14_gram65_right.bind (run row26369Orientation.signs 33 0xa097a093a953a951a08791a5a395a195a982a8329130a387a187a832a395a374a9829072827121808270a497a3879274217490748043807284714271427073407140) = box26369_14_gram67_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0xa097a093a953a951a08791a5a395a195a982a8329130a387a187a832a395a374a9829072827121808270a497a3879274217490748043807284714271427073407140 box26369_14_gram67_run0_eq (box26369_14_gram67_run32_eq)

def box26369_14_gram67 : Tree 12 := .close 33 0xa097a093a953a951a08791a5a395a195a982a8329130a387a187a832a395a374a9829072827121808270a497a3879274217490748043807284714271427073407140
private theorem box26369_14_gram67_checked : box26369_14_gram67.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram67_run (by decide +kernel)

def box26369_14_gram65 : Tree 12 := .split 4 0x7341327071407130 4 7 (-51347244694185) box26369_14_gram66 box26369_14_gram67
private theorem box26369_14_gram65_checked : box26369_14_gram65.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box26369_14_gram65_run box26369_14_gram65_left_eq box26369_14_gram65_right_eq box26369_14_gram66_checked box26369_14_gram67_checked

private def box26369_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram64_right.bind (run row26369Orientation.signs 6 0x213082733270734071307320))).map Grid.toRows)
private def box26369_14_gram68_run0 : Option (Grid 12) := box26369_14_gram68_run0Rows.map Grid.ofRows
private theorem box26369_14_gram68_run0_eq : (box26369_14_gram64_right.bind (run row26369Orientation.signs 6 0x213082733270734071307320)) = box26369_14_gram68_run0 := by decide +kernel

private theorem box26369_14_gram68_run : box26369_14_gram64_right.bind (run row26369Orientation.signs 6 0x213082733270734071307320) = box26369_14_gram68_run0 :=
  box26369_14_gram68_run0_eq

private def box26369_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram68_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box26369_14_gram68_left : Option (Grid 12) := box26369_14_gram68_leftRows.map Grid.ofRows
private theorem box26369_14_gram68_left_eq : splitChild? row26369Orientation.signs box26369_14_gram68_run0 0 0 4 7 (-51347244694185) false = box26369_14_gram68_left := by decide +kernel

private def box26369_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_14_gram68_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box26369_14_gram68_right : Option (Grid 12) := box26369_14_gram68_rightRows.map Grid.ofRows
private theorem box26369_14_gram68_right_eq : splitChild? row26369Orientation.signs box26369_14_gram68_run0 0 0 4 7 (-51347244694185) true = box26369_14_gram68_right := by decide +kernel

private def box26369_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram68_left.bind (run row26369Orientation.signs 19 0xa05150a3a051a387a187a395a982a832a387a395a374a0749283a497a9828271327073407140))).map Grid.toRows)
private def box26369_14_gram69_run0 : Option (Grid 12) := box26369_14_gram69_run0Rows.map Grid.ofRows
private theorem box26369_14_gram69_run0_eq : (box26369_14_gram68_left.bind (run row26369Orientation.signs 19 0xa05150a3a051a387a187a395a982a832a387a395a374a0749283a497a9828271327073407140)) = box26369_14_gram69_run0 := by decide +kernel

private theorem box26369_14_gram69_run : box26369_14_gram68_left.bind (run row26369Orientation.signs 19 0xa05150a3a051a387a187a395a982a832a387a395a374a0749283a497a9828271327073407140) = box26369_14_gram69_run0 :=
  box26369_14_gram69_run0_eq

def box26369_14_gram69 : Tree 12 := .close 19 0xa05150a3a051a387a187a395a982a832a387a395a374a0749283a497a9828271327073407140
private theorem box26369_14_gram69_checked : box26369_14_gram69.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box26369_14_gram69_run (by decide +kernel)

private def box26369_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram68_right.bind (run row26369Orientation.signs 32 0x82919281213032a891a5a395a982a832928182712180804384a791a5a395a971a430a387a187a087a395a074a9828072a832a471a497a387a187a39592838073a982a872a372827173407140))).map Grid.toRows)
private def box26369_14_gram70_run0 : Option (Grid 12) := box26369_14_gram70_run0Rows.map Grid.ofRows
private theorem box26369_14_gram70_run0_eq : (box26369_14_gram68_right.bind (run row26369Orientation.signs 32 0x82919281213032a891a5a395a982a832928182712180804384a791a5a395a971a430a387a187a087a395a074a9828072a832a471a497a387a187a39592838073a982a872a372827173407140)) = box26369_14_gram70_run0 := by decide +kernel

private def box26369_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_14_gram70_run0.bind (run row26369Orientation.signs 6 0x82919281213032a891a5a395))).map Grid.toRows)
private def box26369_14_gram70_run32 : Option (Grid 12) := box26369_14_gram70_run32Rows.map Grid.ofRows
private theorem box26369_14_gram70_run32_eq : (box26369_14_gram70_run0.bind (run row26369Orientation.signs 6 0x82919281213032a891a5a395)) = box26369_14_gram70_run32 := by decide +kernel

private theorem box26369_14_gram70_run : box26369_14_gram68_right.bind (run row26369Orientation.signs 38 0x82919281213032a891a5a395a982a832928182712180804384a791a5a395a971a430a387a187a087a395a074a9828072a832a471a497a387a187a39592838073a982a872a372827173407140) = box26369_14_gram70_run32 :=
  run_from_eq row26369Orientation.signs 32 6 0x82919281213032a891a5a395a982a832928182712180804384a791a5a395a971a430a387a187a087a395a074a9828072a832a471a497a387a187a39592838073a982a872a372827173407140 box26369_14_gram70_run0_eq (box26369_14_gram70_run32_eq)

def box26369_14_gram70 : Tree 12 := .close 38 0x82919281213032a891a5a395a982a832928182712180804384a791a5a395a971a430a387a187a087a395a074a9828072a832a471a497a387a187a39592838073a982a872a372827173407140
private theorem box26369_14_gram70_checked : box26369_14_gram70.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box26369_14_gram70_run (by decide +kernel)

def box26369_14_gram68 : Tree 12 := .split 6 0x213082733270734071307320 4 7 (-51347244694185) box26369_14_gram69 box26369_14_gram70
private theorem box26369_14_gram68_checked : box26369_14_gram68.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram68_run box26369_14_gram68_left_eq box26369_14_gram68_right_eq box26369_14_gram69_checked box26369_14_gram70_checked

def box26369_14_gram64 : Tree 12 := .split 0 0x0 0 7 (186760539307031) box26369_14_gram65 box26369_14_gram68
private theorem box26369_14_gram64_checked : box26369_14_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram64_run box26369_14_gram64_left_eq box26369_14_gram64_right_eq box26369_14_gram65_checked box26369_14_gram68_checked

def box26369_14_gram56 : Tree 12 := .split 0 0x0 4 7 (-73916127129659) box26369_14_gram57 box26369_14_gram64
private theorem box26369_14_gram56_checked : box26369_14_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram56_run box26369_14_gram56_left_eq box26369_14_gram56_right_eq box26369_14_gram57_checked box26369_14_gram64_checked

def box26369_14_gram40 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box26369_14_gram41 box26369_14_gram56
private theorem box26369_14_gram40_checked : box26369_14_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram40_run box26369_14_gram40_left_eq box26369_14_gram40_right_eq box26369_14_gram41_checked box26369_14_gram56_checked

def box26369_14_gram28 : Tree 12 := .split 0 0x0 4 7 (-119053892000608) box26369_14_gram29 box26369_14_gram40
theorem box26369_14_gram28_checked : box26369_14_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_14_gram28_run box26369_14_gram28_left_eq box26369_14_gram28_right_eq box26369_14_gram29_checked box26369_14_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

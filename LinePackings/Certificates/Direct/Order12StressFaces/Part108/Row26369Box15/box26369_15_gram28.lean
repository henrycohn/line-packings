module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box15.Bounds

/-! # Gram checks for row 26369 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_15_gram28_run : box26369_15_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram0_right

private def box26369_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram0_right 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box26369_15_gram28_left : Option (Grid 12) := box26369_15_gram28_leftRows.map Grid.ofRows
private theorem box26369_15_gram28_left_eq : splitChild? row26369Orientation.signs box26369_15_gram0_right 0 0 4 7 (-119787614801521) false = box26369_15_gram28_left := by decide +kernel

private def box26369_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram0_right 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box26369_15_gram28_right : Option (Grid 12) := box26369_15_gram28_rightRows.map Grid.ofRows
private theorem box26369_15_gram28_right_eq : splitChild? row26369Orientation.signs box26369_15_gram0_right 0 0 4 7 (-119787614801521) true = box26369_15_gram28_right := by decide +kernel

private def box26369_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram28_left.bind (run row26369Orientation.signs 1 0x8497))).map Grid.toRows)
private def box26369_15_gram29_run0 : Option (Grid 12) := box26369_15_gram29_run0Rows.map Grid.ofRows
private theorem box26369_15_gram29_run0_eq : (box26369_15_gram28_left.bind (run row26369Orientation.signs 1 0x8497)) = box26369_15_gram29_run0 := by decide +kernel

private theorem box26369_15_gram29_run : box26369_15_gram28_left.bind (run row26369Orientation.signs 1 0x8497) = box26369_15_gram29_run0 :=
  box26369_15_gram29_run0_eq

private def box26369_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram29_run0 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box26369_15_gram29_left : Option (Grid 12) := box26369_15_gram29_leftRows.map Grid.ofRows
private theorem box26369_15_gram29_left_eq : splitChild? row26369Orientation.signs box26369_15_gram29_run0 0 0 0 7 (164743236225479) false = box26369_15_gram29_left := by decide +kernel

private def box26369_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram29_run0 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box26369_15_gram29_right : Option (Grid 12) := box26369_15_gram29_rightRows.map Grid.ofRows
private theorem box26369_15_gram29_right_eq : splitChild? row26369Orientation.signs box26369_15_gram29_run0 0 0 0 7 (164743236225479) true = box26369_15_gram29_right := by decide +kernel

private theorem box26369_15_gram30_run : box26369_15_gram29_left.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram29_left :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram29_left

private def box26369_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram29_left 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box26369_15_gram30_left : Option (Grid 12) := box26369_15_gram30_leftRows.map Grid.ofRows
private theorem box26369_15_gram30_left_eq : splitChild? row26369Orientation.signs box26369_15_gram29_left 0 0 4 7 (-164743236225480) false = box26369_15_gram30_left := by decide +kernel

private def box26369_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram29_left 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box26369_15_gram30_right : Option (Grid 12) := box26369_15_gram30_rightRows.map Grid.ofRows
private theorem box26369_15_gram30_right_eq : splitChild? row26369Orientation.signs box26369_15_gram29_left 0 0 4 7 (-164743236225480) true = box26369_15_gram30_right := by decide +kernel

private def box26369_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram30_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_15_gram31_run0 : Option (Grid 12) := box26369_15_gram31_run0Rows.map Grid.ofRows
private theorem box26369_15_gram31_run0_eq : (box26369_15_gram30_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_15_gram31_run0 := by decide +kernel

private theorem box26369_15_gram31_run : box26369_15_gram30_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_15_gram31_run0 :=
  box26369_15_gram31_run0_eq

def box26369_15_gram31 : Tree 12 := .close 1 0x8074
private theorem box26369_15_gram31_checked : box26369_15_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram31_run (by decide +kernel)

private def box26369_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram30_right.bind (run row26369Orientation.signs 1 0x9674))).map Grid.toRows)
private def box26369_15_gram32_run0 : Option (Grid 12) := box26369_15_gram32_run0Rows.map Grid.ofRows
private theorem box26369_15_gram32_run0_eq : (box26369_15_gram30_right.bind (run row26369Orientation.signs 1 0x9674)) = box26369_15_gram32_run0 := by decide +kernel

private theorem box26369_15_gram32_run : box26369_15_gram30_right.bind (run row26369Orientation.signs 1 0x9674) = box26369_15_gram32_run0 :=
  box26369_15_gram32_run0_eq

private def box26369_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram32_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26369_15_gram32_left : Option (Grid 12) := box26369_15_gram32_leftRows.map Grid.ofRows
private theorem box26369_15_gram32_left_eq : splitChild? row26369Orientation.signs box26369_15_gram32_run0 0 0 0 7 (142265425513499) false = box26369_15_gram32_left := by decide +kernel

private def box26369_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram32_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26369_15_gram32_right : Option (Grid 12) := box26369_15_gram32_rightRows.map Grid.ofRows
private theorem box26369_15_gram32_right_eq : splitChild? row26369Orientation.signs box26369_15_gram32_run0 0 0 0 7 (142265425513499) true = box26369_15_gram32_right := by decide +kernel

private def box26369_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram32_left.bind (run row26369Orientation.signs 18 0x607276949640607276949640907260727694927442319640213090838073427032707340))).map Grid.toRows)
private def box26369_15_gram33_run0 : Option (Grid 12) := box26369_15_gram33_run0Rows.map Grid.ofRows
private theorem box26369_15_gram33_run0_eq : (box26369_15_gram32_left.bind (run row26369Orientation.signs 18 0x607276949640607276949640907260727694927442319640213090838073427032707340)) = box26369_15_gram33_run0 := by decide +kernel

private theorem box26369_15_gram33_run : box26369_15_gram32_left.bind (run row26369Orientation.signs 18 0x607276949640607276949640907260727694927442319640213090838073427032707340) = box26369_15_gram33_run0 :=
  box26369_15_gram33_run0_eq

private def box26369_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram33_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box26369_15_gram33_left : Option (Grid 12) := box26369_15_gram33_leftRows.map Grid.ofRows
private theorem box26369_15_gram33_left_eq : splitChild? row26369Orientation.signs box26369_15_gram33_run0 0 0 4 7 (-142265425513501) false = box26369_15_gram33_left := by decide +kernel

private def box26369_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram33_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box26369_15_gram33_right : Option (Grid 12) := box26369_15_gram33_rightRows.map Grid.ofRows
private theorem box26369_15_gram33_right_eq : splitChild? row26369Orientation.signs box26369_15_gram33_run0 0 0 4 7 (-142265425513501) true = box26369_15_gram33_right := by decide +kernel

private def box26369_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640))).map Grid.toRows)
private def box26369_15_gram34_run0 : Option (Grid 12) := box26369_15_gram34_run0Rows.map Grid.ofRows
private theorem box26369_15_gram34_run0_eq : (box26369_15_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640)) = box26369_15_gram34_run0 := by decide +kernel

private theorem box26369_15_gram34_run : box26369_15_gram33_left.bind (run row26369Orientation.signs 4 0x9076967490747640) = box26369_15_gram34_run0 :=
  box26369_15_gram34_run0_eq

def box26369_15_gram34 : Tree 12 := .close 4 0x9076967490747640
private theorem box26369_15_gram34_checked : box26369_15_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram34_run (by decide +kernel)

private def box26369_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram33_right.bind (run row26369Orientation.signs 3 0x976496707640))).map Grid.toRows)
private def box26369_15_gram35_run0 : Option (Grid 12) := box26369_15_gram35_run0Rows.map Grid.ofRows
private theorem box26369_15_gram35_run0_eq : (box26369_15_gram33_right.bind (run row26369Orientation.signs 3 0x976496707640)) = box26369_15_gram35_run0 := by decide +kernel

private theorem box26369_15_gram35_run : box26369_15_gram33_right.bind (run row26369Orientation.signs 3 0x976496707640) = box26369_15_gram35_run0 :=
  box26369_15_gram35_run0_eq

def box26369_15_gram35 : Tree 12 := .close 3 0x976496707640
private theorem box26369_15_gram35_checked : box26369_15_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram35_run (by decide +kernel)

def box26369_15_gram33 : Tree 12 := .split 18 0x607276949640607276949640907260727694927442319640213090838073427032707340 4 7 (-142265425513501) box26369_15_gram34 box26369_15_gram35
private theorem box26369_15_gram33_checked : box26369_15_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram33_run box26369_15_gram33_left_eq box26369_15_gram33_right_eq box26369_15_gram34_checked box26369_15_gram35_checked

private def box26369_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram32_right.bind (run row26369Orientation.signs 32 0x86938671869096409076769496749364906496836072867163406140762076949683607286717694968386716340614063106072769496407130908380737340))).map Grid.toRows)
private def box26369_15_gram36_run0 : Option (Grid 12) := box26369_15_gram36_run0Rows.map Grid.ofRows
private theorem box26369_15_gram36_run0_eq : (box26369_15_gram32_right.bind (run row26369Orientation.signs 32 0x86938671869096409076769496749364906496836072867163406140762076949683607286717694968386716340614063106072769496407130908380737340)) = box26369_15_gram36_run0 := by decide +kernel

private theorem box26369_15_gram36_run : box26369_15_gram32_right.bind (run row26369Orientation.signs 32 0x86938671869096409076769496749364906496836072867163406140762076949683607286717694968386716340614063106072769496407130908380737340) = box26369_15_gram36_run0 :=
  box26369_15_gram36_run0_eq

def box26369_15_gram36 : Tree 12 := .close 32 0x86938671869096409076769496749364906496836072867163406140762076949683607286717694968386716340614063106072769496407130908380737340
private theorem box26369_15_gram36_checked : box26369_15_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram36_run (by decide +kernel)

def box26369_15_gram32 : Tree 12 := .split 1 0x9674 0 7 (142265425513499) box26369_15_gram33 box26369_15_gram36
private theorem box26369_15_gram32_checked : box26369_15_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram32_run box26369_15_gram32_left_eq box26369_15_gram32_right_eq box26369_15_gram33_checked box26369_15_gram36_checked

def box26369_15_gram30 : Tree 12 := .split 0 0x0 4 7 (-164743236225480) box26369_15_gram31 box26369_15_gram32
private theorem box26369_15_gram30_checked : box26369_15_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram30_run box26369_15_gram30_left_eq box26369_15_gram30_right_eq box26369_15_gram31_checked box26369_15_gram32_checked

private def box26369_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram29_right.bind (run row26369Orientation.signs 32 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087a8767694936473649683607270627481867163406140713076207694718473646072748163407130762063106072706276949640908374818430713080747320))).map Grid.toRows)
private def box26369_15_gram37_run0 : Option (Grid 12) := box26369_15_gram37_run0Rows.map Grid.ofRows
private theorem box26369_15_gram37_run0_eq : (box26369_15_gram29_right.bind (run row26369Orientation.signs 32 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087a8767694936473649683607270627481867163406140713076207694718473646072748163407130762063106072706276949640908374818430713080747320)) = box26369_15_gram37_run0 := by decide +kernel

private def box26369_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram37_run0.bind (run row26369Orientation.signs 24 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087))).map Grid.toRows)
private def box26369_15_gram37_run32 : Option (Grid 12) := box26369_15_gram37_run32Rows.map Grid.ofRows
private theorem box26369_15_gram37_run32_eq : (box26369_15_gram37_run0.bind (run row26369Orientation.signs 24 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087)) = box26369_15_gram37_run32 := by decide +kernel

private theorem box26369_15_gram37_run : box26369_15_gram29_right.bind (run row26369Orientation.signs 56 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087a8767694936473649683607270627481867163406140713076207694718473646072748163407130762063106072706276949640908374818430713080747320) = box26369_15_gram37_run32 :=
  run_from_eq row26369Orientation.signs 32 24 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087a8767694936473649683607270627481867163406140713076207694718473646072748163407130762063106072706276949640908374818430713080747320 box26369_15_gram37_run0_eq (box26369_15_gram37_run32_eq)

def box26369_15_gram37 : Tree 12 := .close 56 0xa076769496747493968360727062a671867163406140713076949364968360727062748186716340614071307620a087a8767694936473649683607270627481867163406140713076207694718473646072748163407130762063106072706276949640908374818430713080747320
private theorem box26369_15_gram37_checked : box26369_15_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram37_run (by decide +kernel)

def box26369_15_gram29 : Tree 12 := .split 1 0x8497 0 7 (164743236225479) box26369_15_gram30 box26369_15_gram37
private theorem box26369_15_gram29_checked : box26369_15_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram29_run box26369_15_gram29_left_eq box26369_15_gram29_right_eq box26369_15_gram30_checked box26369_15_gram37_checked

private theorem box26369_15_gram38_run : box26369_15_gram28_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram28_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram28_right

private def box26369_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram28_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box26369_15_gram38_left : Option (Grid 12) := box26369_15_gram38_leftRows.map Grid.ofRows
private theorem box26369_15_gram38_left_eq : splitChild? row26369Orientation.signs box26369_15_gram28_right 0 0 0 7 (164743236225479) false = box26369_15_gram38_left := by decide +kernel

private def box26369_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram28_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box26369_15_gram38_right : Option (Grid 12) := box26369_15_gram38_rightRows.map Grid.ofRows
private theorem box26369_15_gram38_right_eq : splitChild? row26369Orientation.signs box26369_15_gram28_right 0 0 0 7 (164743236225479) true = box26369_15_gram38_right := by decide +kernel

private def box26369_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram38_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_15_gram39_run0 : Option (Grid 12) := box26369_15_gram39_run0Rows.map Grid.ofRows
private theorem box26369_15_gram39_run0_eq : (box26369_15_gram38_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_15_gram39_run0 := by decide +kernel

private theorem box26369_15_gram39_run : box26369_15_gram38_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_15_gram39_run0 :=
  box26369_15_gram39_run0_eq

private def box26369_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram39_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box26369_15_gram39_left : Option (Grid 12) := box26369_15_gram39_leftRows.map Grid.ofRows
private theorem box26369_15_gram39_left_eq : splitChild? row26369Orientation.signs box26369_15_gram39_run0 0 0 4 7 (-74831993377562) false = box26369_15_gram39_left := by decide +kernel

private def box26369_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram39_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box26369_15_gram39_right : Option (Grid 12) := box26369_15_gram39_rightRows.map Grid.ofRows
private theorem box26369_15_gram39_right_eq : splitChild? row26369Orientation.signs box26369_15_gram39_run0 0 0 4 7 (-74831993377562) true = box26369_15_gram39_right := by decide +kernel

private def box26369_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram39_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_15_gram40_run0 : Option (Grid 12) := box26369_15_gram40_run0Rows.map Grid.ofRows
private theorem box26369_15_gram40_run0_eq : (box26369_15_gram39_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_15_gram40_run0 := by decide +kernel

private theorem box26369_15_gram40_run : box26369_15_gram39_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_15_gram40_run0 :=
  box26369_15_gram40_run0_eq

private def box26369_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram40_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26369_15_gram40_left : Option (Grid 12) := box26369_15_gram40_leftRows.map Grid.ofRows
private theorem box26369_15_gram40_left_eq : splitChild? row26369Orientation.signs box26369_15_gram40_run0 0 0 0 7 (142265425513499) false = box26369_15_gram40_left := by decide +kernel

private def box26369_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram40_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26369_15_gram40_right : Option (Grid 12) := box26369_15_gram40_rightRows.map Grid.ofRows
private theorem box26369_15_gram40_right_eq : splitChild? row26369Orientation.signs box26369_15_gram40_run0 0 0 0 7 (142265425513499) true = box26369_15_gram40_right := by decide +kernel

private def box26369_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram40_left.bind (run row26369Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26369_15_gram41_run0 : Option (Grid 12) := box26369_15_gram41_run0Rows.map Grid.ofRows
private theorem box26369_15_gram41_run0_eq : (box26369_15_gram40_left.bind (run row26369Orientation.signs 2 0x71307340)) = box26369_15_gram41_run0 := by decide +kernel

private theorem box26369_15_gram41_run : box26369_15_gram40_left.bind (run row26369Orientation.signs 2 0x71307340) = box26369_15_gram41_run0 :=
  box26369_15_gram41_run0_eq

private def box26369_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram41_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram41_left : Option (Grid 12) := box26369_15_gram41_leftRows.map Grid.ofRows
private theorem box26369_15_gram41_left_eq : splitChild? row26369Orientation.signs box26369_15_gram41_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram41_left := by decide +kernel

private def box26369_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram41_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram41_right : Option (Grid 12) := box26369_15_gram41_rightRows.map Grid.ofRows
private theorem box26369_15_gram41_right_eq : splitChild? row26369Orientation.signs box26369_15_gram41_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram41_right := by decide +kernel

private def box26369_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram41_left.bind (run row26369Orientation.signs 13 0x40979074907292a3a387a876a374927476214270327073407140))).map Grid.toRows)
private def box26369_15_gram42_run0 : Option (Grid 12) := box26369_15_gram42_run0Rows.map Grid.ofRows
private theorem box26369_15_gram42_run0_eq : (box26369_15_gram41_left.bind (run row26369Orientation.signs 13 0x40979074907292a3a387a876a374927476214270327073407140)) = box26369_15_gram42_run0 := by decide +kernel

private theorem box26369_15_gram42_run : box26369_15_gram41_left.bind (run row26369Orientation.signs 13 0x40979074907292a3a387a876a374927476214270327073407140) = box26369_15_gram42_run0 :=
  box26369_15_gram42_run0_eq

def box26369_15_gram42 : Tree 12 := .close 13 0x40979074907292a3a387a876a374927476214270327073407140
private theorem box26369_15_gram42_checked : box26369_15_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram42_run (by decide +kernel)

private def box26369_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram41_right.bind (run row26369Orientation.signs 23 0x91a5a182a970827091409130a0877094907480939072a87692742174928382738073827176214270327073407140))).map Grid.toRows)
private def box26369_15_gram43_run0 : Option (Grid 12) := box26369_15_gram43_run0Rows.map Grid.ofRows
private theorem box26369_15_gram43_run0_eq : (box26369_15_gram41_right.bind (run row26369Orientation.signs 23 0x91a5a182a970827091409130a0877094907480939072a87692742174928382738073827176214270327073407140)) = box26369_15_gram43_run0 := by decide +kernel

private theorem box26369_15_gram43_run : box26369_15_gram41_right.bind (run row26369Orientation.signs 23 0x91a5a182a970827091409130a0877094907480939072a87692742174928382738073827176214270327073407140) = box26369_15_gram43_run0 :=
  box26369_15_gram43_run0_eq

def box26369_15_gram43 : Tree 12 := .close 23 0x91a5a182a970827091409130a0877094907480939072a87692742174928382738073827176214270327073407140
private theorem box26369_15_gram43_checked : box26369_15_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram43_run (by decide +kernel)

def box26369_15_gram41 : Tree 12 := .split 2 0x71307340 4 7 (-97309804089542) box26369_15_gram42 box26369_15_gram43
private theorem box26369_15_gram41_checked : box26369_15_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram41_run box26369_15_gram41_left_eq box26369_15_gram41_right_eq box26369_15_gram42_checked box26369_15_gram43_checked

private def box26369_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram40_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_15_gram44_run0 : Option (Grid 12) := box26369_15_gram44_run0Rows.map Grid.ofRows
private theorem box26369_15_gram44_run0_eq : (box26369_15_gram40_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_15_gram44_run0 := by decide +kernel

private theorem box26369_15_gram44_run : box26369_15_gram40_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_15_gram44_run0 :=
  box26369_15_gram44_run0_eq

private def box26369_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram44_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram44_left : Option (Grid 12) := box26369_15_gram44_leftRows.map Grid.ofRows
private theorem box26369_15_gram44_left_eq : splitChild? row26369Orientation.signs box26369_15_gram44_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram44_left := by decide +kernel

private def box26369_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram44_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram44_right : Option (Grid 12) := box26369_15_gram44_rightRows.map Grid.ofRows
private theorem box26369_15_gram44_right_eq : splitChild? row26369Orientation.signs box26369_15_gram44_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram44_right := by decide +kernel

private def box26369_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram44_left.bind (run row26369Orientation.signs 19 0x95a3a953a932a387a395a932a832a3959274a93242312140a387a37492748273427032707340))).map Grid.toRows)
private def box26369_15_gram45_run0 : Option (Grid 12) := box26369_15_gram45_run0Rows.map Grid.ofRows
private theorem box26369_15_gram45_run0_eq : (box26369_15_gram44_left.bind (run row26369Orientation.signs 19 0x95a3a953a932a387a395a932a832a3959274a93242312140a387a37492748273427032707340)) = box26369_15_gram45_run0 := by decide +kernel

private theorem box26369_15_gram45_run : box26369_15_gram44_left.bind (run row26369Orientation.signs 19 0x95a3a953a932a387a395a932a832a3959274a93242312140a387a37492748273427032707340) = box26369_15_gram45_run0 :=
  box26369_15_gram45_run0_eq

def box26369_15_gram45 : Tree 12 := .close 19 0x95a3a953a932a387a395a932a832a3959274a93242312140a387a37492748273427032707340
private theorem box26369_15_gram45_checked : box26369_15_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram45_run (by decide +kernel)

private def box26369_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram44_right.bind (run row26369Orientation.signs 32 0xa281a871a890218082708130a1958093a9409130a4978097a087a07490748093a4739072a932a387a876a3749274928382738073827176214270327073407140))).map Grid.toRows)
private def box26369_15_gram46_run0 : Option (Grid 12) := box26369_15_gram46_run0Rows.map Grid.ofRows
private theorem box26369_15_gram46_run0_eq : (box26369_15_gram44_right.bind (run row26369Orientation.signs 32 0xa281a871a890218082708130a1958093a9409130a4978097a087a07490748093a4739072a932a387a876a3749274928382738073827176214270327073407140)) = box26369_15_gram46_run0 := by decide +kernel

private theorem box26369_15_gram46_run : box26369_15_gram44_right.bind (run row26369Orientation.signs 32 0xa281a871a890218082708130a1958093a9409130a4978097a087a07490748093a4739072a932a387a876a3749274928382738073827176214270327073407140) = box26369_15_gram46_run0 :=
  box26369_15_gram46_run0_eq

def box26369_15_gram46 : Tree 12 := .close 32 0xa281a871a890218082708130a1958093a9409130a4978097a087a07490748093a4739072a932a387a876a3749274928382738073827176214270327073407140
private theorem box26369_15_gram46_checked : box26369_15_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram46_run (by decide +kernel)

def box26369_15_gram44 : Tree 12 := .split 1 0x7130 4 7 (-97309804089542) box26369_15_gram45 box26369_15_gram46
private theorem box26369_15_gram44_checked : box26369_15_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram44_run box26369_15_gram44_left_eq box26369_15_gram44_right_eq box26369_15_gram45_checked box26369_15_gram46_checked

def box26369_15_gram40 : Tree 12 := .split 1 0xa497 0 7 (142265425513499) box26369_15_gram41 box26369_15_gram44
private theorem box26369_15_gram40_checked : box26369_15_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram40_run box26369_15_gram40_left_eq box26369_15_gram40_right_eq box26369_15_gram41_checked box26369_15_gram44_checked

private theorem box26369_15_gram47_run : box26369_15_gram39_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram39_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram39_right

private def box26369_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram39_right 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box26369_15_gram47_left : Option (Grid 12) := box26369_15_gram47_leftRows.map Grid.ofRows
private theorem box26369_15_gram47_left_eq : splitChild? row26369Orientation.signs box26369_15_gram39_right 0 0 4 7 (-52354182665582) false = box26369_15_gram47_left := by decide +kernel

private def box26369_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram39_right 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box26369_15_gram47_right : Option (Grid 12) := box26369_15_gram47_rightRows.map Grid.ofRows
private theorem box26369_15_gram47_right_eq : splitChild? row26369Orientation.signs box26369_15_gram39_right 0 0 4 7 (-52354182665582) true = box26369_15_gram47_right := by decide +kernel

private def box26369_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram47_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_15_gram48_run0 : Option (Grid 12) := box26369_15_gram48_run0Rows.map Grid.ofRows
private theorem box26369_15_gram48_run0_eq : (box26369_15_gram47_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_15_gram48_run0 := by decide +kernel

private theorem box26369_15_gram48_run : box26369_15_gram47_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_15_gram48_run0 :=
  box26369_15_gram48_run0_eq

private def box26369_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram48_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26369_15_gram48_left : Option (Grid 12) := box26369_15_gram48_leftRows.map Grid.ofRows
private theorem box26369_15_gram48_left_eq : splitChild? row26369Orientation.signs box26369_15_gram48_run0 0 0 0 7 (142265425513499) false = box26369_15_gram48_left := by decide +kernel

private def box26369_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram48_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26369_15_gram48_right : Option (Grid 12) := box26369_15_gram48_rightRows.map Grid.ofRows
private theorem box26369_15_gram48_right_eq : splitChild? row26369Orientation.signs box26369_15_gram48_run0 0 0 0 7 (142265425513499) true = box26369_15_gram48_right := by decide +kernel

private def box26369_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram48_left.bind (run row26369Orientation.signs 21 0x91a5a982a182a890928021808270914080939130a0879074804390728470927480738271427073407140))).map Grid.toRows)
private def box26369_15_gram49_run0 : Option (Grid 12) := box26369_15_gram49_run0Rows.map Grid.ofRows
private theorem box26369_15_gram49_run0_eq : (box26369_15_gram48_left.bind (run row26369Orientation.signs 21 0x91a5a982a182a890928021808270914080939130a0879074804390728470927480738271427073407140)) = box26369_15_gram49_run0 := by decide +kernel

private theorem box26369_15_gram49_run : box26369_15_gram48_left.bind (run row26369Orientation.signs 21 0x91a5a982a182a890928021808270914080939130a0879074804390728470927480738271427073407140) = box26369_15_gram49_run0 :=
  box26369_15_gram49_run0_eq

def box26369_15_gram49 : Tree 12 := .close 21 0x91a5a982a182a890928021808270914080939130a0879074804390728470927480738271427073407140
private theorem box26369_15_gram49_checked : box26369_15_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram49_run (by decide +kernel)

private def box26369_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram48_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a0748143a982a8218490218084708270a19580939130809790749072a3749274427073407140))).map Grid.toRows)
private def box26369_15_gram50_run0 : Option (Grid 12) := box26369_15_gram50_run0Rows.map Grid.ofRows
private theorem box26369_15_gram50_run0_eq : (box26369_15_gram48_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a0748143a982a8218490218084708270a19580939130809790749072a3749274427073407140)) = box26369_15_gram50_run0 := by decide +kernel

private theorem box26369_15_gram50_run : box26369_15_gram48_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a0748143a982a8218490218084708270a19580939130809790749072a3749274427073407140) = box26369_15_gram50_run0 :=
  box26369_15_gram50_run0_eq

def box26369_15_gram50 : Tree 12 := .close 25 0xa031a387a187a087a395a195a0748143a982a8218490218084708270a19580939130809790749072a3749274427073407140
private theorem box26369_15_gram50_checked : box26369_15_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram50_run (by decide +kernel)

def box26369_15_gram48 : Tree 12 := .split 1 0xa497 0 7 (142265425513499) box26369_15_gram49 box26369_15_gram50
private theorem box26369_15_gram48_checked : box26369_15_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram48_run box26369_15_gram48_left_eq box26369_15_gram48_right_eq box26369_15_gram49_checked box26369_15_gram50_checked

private def box26369_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram47_right.bind (run row26369Orientation.signs 4 0x9274807342707340))).map Grid.toRows)
private def box26369_15_gram51_run0 : Option (Grid 12) := box26369_15_gram51_run0Rows.map Grid.ofRows
private theorem box26369_15_gram51_run0_eq : (box26369_15_gram47_right.bind (run row26369Orientation.signs 4 0x9274807342707340)) = box26369_15_gram51_run0 := by decide +kernel

private theorem box26369_15_gram51_run : box26369_15_gram47_right.bind (run row26369Orientation.signs 4 0x9274807342707340) = box26369_15_gram51_run0 :=
  box26369_15_gram51_run0_eq

private def box26369_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram51_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box26369_15_gram51_left : Option (Grid 12) := box26369_15_gram51_leftRows.map Grid.ofRows
private theorem box26369_15_gram51_left_eq : splitChild? row26369Orientation.signs box26369_15_gram51_run0 0 0 0 7 (142265425513499) false = box26369_15_gram51_left := by decide +kernel

private def box26369_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram51_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box26369_15_gram51_right : Option (Grid 12) := box26369_15_gram51_rightRows.map Grid.ofRows
private theorem box26369_15_gram51_right_eq : splitChild? row26369Orientation.signs box26369_15_gram51_run0 0 0 0 7 (142265425513499) true = box26369_15_gram51_right := by decide +kernel

private def box26369_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram51_left.bind (run row26369Orientation.signs 32 0x90a880a7a097a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a9829072847082709130213092748073907282714270327073407140))).map Grid.toRows)
private def box26369_15_gram52_run0 : Option (Grid 12) := box26369_15_gram52_run0Rows.map Grid.ofRows
private theorem box26369_15_gram52_run0_eq : (box26369_15_gram51_left.bind (run row26369Orientation.signs 32 0x90a880a7a097a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a9829072847082709130213092748073907282714270327073407140)) = box26369_15_gram52_run0 := by decide +kernel

private def box26369_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram52_run0.bind (run row26369Orientation.signs 1 0x90a8))).map Grid.toRows)
private def box26369_15_gram52_run32 : Option (Grid 12) := box26369_15_gram52_run32Rows.map Grid.ofRows
private theorem box26369_15_gram52_run32_eq : (box26369_15_gram52_run0.bind (run row26369Orientation.signs 1 0x90a8)) = box26369_15_gram52_run32 := by decide +kernel

private theorem box26369_15_gram52_run : box26369_15_gram51_left.bind (run row26369Orientation.signs 33 0x90a880a7a097a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a9829072847082709130213092748073907282714270327073407140) = box26369_15_gram52_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0x90a880a7a097a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a9829072847082709130213092748073907282714270327073407140 box26369_15_gram52_run0_eq (box26369_15_gram52_run32_eq)

def box26369_15_gram52 : Tree 12 := .close 33 0x90a880a7a097a953a871a951a821a321a387a187a087a195a982a821827091409130a1958043a9829072847082709130213092748073907282714270327073407140
private theorem box26369_15_gram52_checked : box26369_15_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram52_run (by decide +kernel)

private def box26369_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram51_right.bind (run row26369Orientation.signs 18 0xa387a187a821a1959130a982907282709274217490748043a37284714270327073407140))).map Grid.toRows)
private def box26369_15_gram53_run0 : Option (Grid 12) := box26369_15_gram53_run0Rows.map Grid.ofRows
private theorem box26369_15_gram53_run0_eq : (box26369_15_gram51_right.bind (run row26369Orientation.signs 18 0xa387a187a821a1959130a982907282709274217490748043a37284714270327073407140)) = box26369_15_gram53_run0 := by decide +kernel

private theorem box26369_15_gram53_run : box26369_15_gram51_right.bind (run row26369Orientation.signs 18 0xa387a187a821a1959130a982907282709274217490748043a37284714270327073407140) = box26369_15_gram53_run0 :=
  box26369_15_gram53_run0_eq

private def box26369_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram53_run0 0 0 0 7 (153504330869489) false).map Grid.toRows)
private def box26369_15_gram53_left : Option (Grid 12) := box26369_15_gram53_leftRows.map Grid.ofRows
private theorem box26369_15_gram53_left_eq : splitChild? row26369Orientation.signs box26369_15_gram53_run0 0 0 0 7 (153504330869489) false = box26369_15_gram53_left := by decide +kernel

private def box26369_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram53_run0 0 0 0 7 (153504330869489) true).map Grid.toRows)
private def box26369_15_gram53_right : Option (Grid 12) := box26369_15_gram53_rightRows.map Grid.ofRows
private theorem box26369_15_gram53_right_eq : splitChild? row26369Orientation.signs box26369_15_gram53_run0 0 0 0 7 (153504330869489) true = box26369_15_gram53_right := by decide +kernel

private def box26369_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram53_left.bind (run row26369Orientation.signs 13 0xa2312130a387a395a195a982a8328271a3213270217073407140))).map Grid.toRows)
private def box26369_15_gram54_run0 : Option (Grid 12) := box26369_15_gram54_run0Rows.map Grid.ofRows
private theorem box26369_15_gram54_run0_eq : (box26369_15_gram53_left.bind (run row26369Orientation.signs 13 0xa2312130a387a395a195a982a8328271a3213270217073407140)) = box26369_15_gram54_run0 := by decide +kernel

private theorem box26369_15_gram54_run : box26369_15_gram53_left.bind (run row26369Orientation.signs 13 0xa2312130a387a395a195a982a8328271a3213270217073407140) = box26369_15_gram54_run0 :=
  box26369_15_gram54_run0_eq

def box26369_15_gram54 : Tree 12 := .close 13 0xa2312130a387a395a195a982a8328271a3213270217073407140
private theorem box26369_15_gram54_checked : box26369_15_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram54_run (by decide +kernel)

private def box26369_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram53_right.bind (run row26369Orientation.signs 18 0xa293a953a951934191409130a38791a5a3959074a9828271a82121808270327073407140))).map Grid.toRows)
private def box26369_15_gram55_run0 : Option (Grid 12) := box26369_15_gram55_run0Rows.map Grid.ofRows
private theorem box26369_15_gram55_run0_eq : (box26369_15_gram53_right.bind (run row26369Orientation.signs 18 0xa293a953a951934191409130a38791a5a3959074a9828271a82121808270327073407140)) = box26369_15_gram55_run0 := by decide +kernel

private theorem box26369_15_gram55_run : box26369_15_gram53_right.bind (run row26369Orientation.signs 18 0xa293a953a951934191409130a38791a5a3959074a9828271a82121808270327073407140) = box26369_15_gram55_run0 :=
  box26369_15_gram55_run0_eq

def box26369_15_gram55 : Tree 12 := .close 18 0xa293a953a951934191409130a38791a5a3959074a9828271a82121808270327073407140
private theorem box26369_15_gram55_checked : box26369_15_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram55_run (by decide +kernel)

def box26369_15_gram53 : Tree 12 := .split 18 0xa387a187a821a1959130a982907282709274217490748043a37284714270327073407140 0 7 (153504330869489) box26369_15_gram54 box26369_15_gram55
private theorem box26369_15_gram53_checked : box26369_15_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram53_run box26369_15_gram53_left_eq box26369_15_gram53_right_eq box26369_15_gram54_checked box26369_15_gram55_checked

def box26369_15_gram51 : Tree 12 := .split 4 0x9274807342707340 0 7 (142265425513499) box26369_15_gram52 box26369_15_gram53
private theorem box26369_15_gram51_checked : box26369_15_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram51_run box26369_15_gram51_left_eq box26369_15_gram51_right_eq box26369_15_gram52_checked box26369_15_gram53_checked

def box26369_15_gram47 : Tree 12 := .split 0 0x0 4 7 (-52354182665582) box26369_15_gram48 box26369_15_gram51
private theorem box26369_15_gram47_checked : box26369_15_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram47_run box26369_15_gram47_left_eq box26369_15_gram47_right_eq box26369_15_gram48_checked box26369_15_gram51_checked

def box26369_15_gram39 : Tree 12 := .split 1 0x7130 4 7 (-74831993377562) box26369_15_gram40 box26369_15_gram47
private theorem box26369_15_gram39_checked : box26369_15_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram39_run box26369_15_gram39_left_eq box26369_15_gram39_right_eq box26369_15_gram40_checked box26369_15_gram47_checked

private def box26369_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram38_right.bind (run row26369Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26369_15_gram56_run0 : Option (Grid 12) := box26369_15_gram56_run0Rows.map Grid.ofRows
private theorem box26369_15_gram56_run0_eq : (box26369_15_gram38_right.bind (run row26369Orientation.signs 1 0x7320)) = box26369_15_gram56_run0 := by decide +kernel

private theorem box26369_15_gram56_run : box26369_15_gram38_right.bind (run row26369Orientation.signs 1 0x7320) = box26369_15_gram56_run0 :=
  box26369_15_gram56_run0_eq

private def box26369_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram56_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box26369_15_gram56_left : Option (Grid 12) := box26369_15_gram56_leftRows.map Grid.ofRows
private theorem box26369_15_gram56_left_eq : splitChild? row26369Orientation.signs box26369_15_gram56_run0 0 0 4 7 (-74831993377562) false = box26369_15_gram56_left := by decide +kernel

private def box26369_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram56_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box26369_15_gram56_right : Option (Grid 12) := box26369_15_gram56_rightRows.map Grid.ofRows
private theorem box26369_15_gram56_right_eq : splitChild? row26369Orientation.signs box26369_15_gram56_run0 0 0 4 7 (-74831993377562) true = box26369_15_gram56_right := by decide +kernel

private def box26369_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram56_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_15_gram57_run0 : Option (Grid 12) := box26369_15_gram57_run0Rows.map Grid.ofRows
private theorem box26369_15_gram57_run0_eq : (box26369_15_gram56_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_15_gram57_run0 := by decide +kernel

private theorem box26369_15_gram57_run : box26369_15_gram56_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_15_gram57_run0 :=
  box26369_15_gram57_run0_eq

private def box26369_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram57_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box26369_15_gram57_left : Option (Grid 12) := box26369_15_gram57_leftRows.map Grid.ofRows
private theorem box26369_15_gram57_left_eq : splitChild? row26369Orientation.signs box26369_15_gram57_run0 0 0 0 7 (187221046937459) false = box26369_15_gram57_left := by decide +kernel

private def box26369_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram57_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box26369_15_gram57_right : Option (Grid 12) := box26369_15_gram57_rightRows.map Grid.ofRows
private theorem box26369_15_gram57_right_eq : splitChild? row26369Orientation.signs box26369_15_gram57_run0 0 0 0 7 (187221046937459) true = box26369_15_gram57_right := by decide +kernel

private def box26369_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram57_left.bind (run row26369Orientation.signs 5 0x42317130213032707340))).map Grid.toRows)
private def box26369_15_gram58_run0 : Option (Grid 12) := box26369_15_gram58_run0Rows.map Grid.ofRows
private theorem box26369_15_gram58_run0_eq : (box26369_15_gram57_left.bind (run row26369Orientation.signs 5 0x42317130213032707340)) = box26369_15_gram58_run0 := by decide +kernel

private theorem box26369_15_gram58_run : box26369_15_gram57_left.bind (run row26369Orientation.signs 5 0x42317130213032707340) = box26369_15_gram58_run0 :=
  box26369_15_gram58_run0_eq

private def box26369_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram58_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram58_left : Option (Grid 12) := box26369_15_gram58_leftRows.map Grid.ofRows
private theorem box26369_15_gram58_left_eq : splitChild? row26369Orientation.signs box26369_15_gram58_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram58_left := by decide +kernel

private def box26369_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram58_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram58_right : Option (Grid 12) := box26369_15_gram58_rightRows.map Grid.ofRows
private theorem box26369_15_gram58_right_eq : splitChild? row26369Orientation.signs box26369_15_gram58_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram58_right := by decide +kernel

private def box26369_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram58_left.bind (run row26369Orientation.signs 32 0x973232919231932121a0a140a4303210a497219793a591a59274a07492a3a043a93242a0a497a387a187a087a074a932a832a471a497a39592749283a9328271423182702130a387a374927480734270327073407140))).map Grid.toRows)
private def box26369_15_gram59_run0 : Option (Grid 12) := box26369_15_gram59_run0Rows.map Grid.ofRows
private theorem box26369_15_gram59_run0_eq : (box26369_15_gram58_left.bind (run row26369Orientation.signs 32 0x973232919231932121a0a140a4303210a497219793a591a59274a07492a3a043a93242a0a497a387a187a087a074a932a832a471a497a39592749283a9328271423182702130a387a374927480734270327073407140)) = box26369_15_gram59_run0 := by decide +kernel

private def box26369_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram59_run0.bind (run row26369Orientation.signs 11 0x973232919231932121a0a140a4303210a497219793a5))).map Grid.toRows)
private def box26369_15_gram59_run32 : Option (Grid 12) := box26369_15_gram59_run32Rows.map Grid.ofRows
private theorem box26369_15_gram59_run32_eq : (box26369_15_gram59_run0.bind (run row26369Orientation.signs 11 0x973232919231932121a0a140a4303210a497219793a5)) = box26369_15_gram59_run32 := by decide +kernel

private theorem box26369_15_gram59_run : box26369_15_gram58_left.bind (run row26369Orientation.signs 43 0x973232919231932121a0a140a4303210a497219793a591a59274a07492a3a043a93242a0a497a387a187a087a074a932a832a471a497a39592749283a9328271423182702130a387a374927480734270327073407140) = box26369_15_gram59_run32 :=
  run_from_eq row26369Orientation.signs 32 11 0x973232919231932121a0a140a4303210a497219793a591a59274a07492a3a043a93242a0a497a387a187a087a074a932a832a471a497a39592749283a9328271423182702130a387a374927480734270327073407140 box26369_15_gram59_run0_eq (box26369_15_gram59_run32_eq)

def box26369_15_gram59 : Tree 12 := .close 43 0x973232919231932121a0a140a4303210a497219793a591a59274a07492a3a043a93242a0a497a387a187a087a074a932a832a471a497a39592749283a9328271423182702130a387a374927480734270327073407140
private theorem box26369_15_gram59_checked : box26369_15_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram59_run (by decide +kernel)

private def box26369_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram58_right.bind (run row26369Orientation.signs 25 0x7194917491a5a932a387a187a832a395a374a932a497a37492749283a93242312130a497a387a37482734270327073407140))).map Grid.toRows)
private def box26369_15_gram60_run0 : Option (Grid 12) := box26369_15_gram60_run0Rows.map Grid.ofRows
private theorem box26369_15_gram60_run0_eq : (box26369_15_gram58_right.bind (run row26369Orientation.signs 25 0x7194917491a5a932a387a187a832a395a374a932a497a37492749283a93242312130a497a387a37482734270327073407140)) = box26369_15_gram60_run0 := by decide +kernel

private theorem box26369_15_gram60_run : box26369_15_gram58_right.bind (run row26369Orientation.signs 25 0x7194917491a5a932a387a187a832a395a374a932a497a37492749283a93242312130a497a387a37482734270327073407140) = box26369_15_gram60_run0 :=
  box26369_15_gram60_run0_eq

def box26369_15_gram60 : Tree 12 := .close 25 0x7194917491a5a932a387a187a832a395a374a932a497a37492749283a93242312130a497a387a37482734270327073407140
private theorem box26369_15_gram60_checked : box26369_15_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram60_run (by decide +kernel)

def box26369_15_gram58 : Tree 12 := .split 5 0x42317130213032707340 4 7 (-97309804089542) box26369_15_gram59 box26369_15_gram60
private theorem box26369_15_gram58_checked : box26369_15_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram58_run box26369_15_gram58_left_eq box26369_15_gram58_right_eq box26369_15_gram59_checked box26369_15_gram60_checked

private def box26369_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_15_gram61_run0 : Option (Grid 12) := box26369_15_gram61_run0Rows.map Grid.ofRows
private theorem box26369_15_gram61_run0_eq : (box26369_15_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_15_gram61_run0 := by decide +kernel

private theorem box26369_15_gram61_run : box26369_15_gram57_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_15_gram61_run0 :=
  box26369_15_gram61_run0_eq

private def box26369_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram61_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box26369_15_gram61_left : Option (Grid 12) := box26369_15_gram61_leftRows.map Grid.ofRows
private theorem box26369_15_gram61_left_eq : splitChild? row26369Orientation.signs box26369_15_gram61_run0 0 0 4 7 (-97309804089542) false = box26369_15_gram61_left := by decide +kernel

private def box26369_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram61_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box26369_15_gram61_right : Option (Grid 12) := box26369_15_gram61_rightRows.map Grid.ofRows
private theorem box26369_15_gram61_right_eq : splitChild? row26369Orientation.signs box26369_15_gram61_run0 0 0 4 7 (-97309804089542) true = box26369_15_gram61_right := by decide +kernel

private def box26369_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram61_left.bind (run row26369Orientation.signs 26 0xa043a497a387a395a074a932a840a4979274a9324297a387a087a876a3749274a07480749283a471847182713270764073407140))).map Grid.toRows)
private def box26369_15_gram62_run0 : Option (Grid 12) := box26369_15_gram62_run0Rows.map Grid.ofRows
private theorem box26369_15_gram62_run0_eq : (box26369_15_gram61_left.bind (run row26369Orientation.signs 26 0xa043a497a387a395a074a932a840a4979274a9324297a387a087a876a3749274a07480749283a471847182713270764073407140)) = box26369_15_gram62_run0 := by decide +kernel

private theorem box26369_15_gram62_run : box26369_15_gram61_left.bind (run row26369Orientation.signs 26 0xa043a497a387a395a074a932a840a4979274a9324297a387a087a876a3749274a07480749283a471847182713270764073407140) = box26369_15_gram62_run0 :=
  box26369_15_gram62_run0_eq

def box26369_15_gram62 : Tree 12 := .close 26 0xa043a497a387a395a074a932a840a4979274a9324297a387a087a876a3749274a07480749283a471847182713270764073407140
private theorem box26369_15_gram62_checked : box26369_15_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram62_run (by decide +kernel)

private def box26369_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram61_right.bind (run row26369Orientation.signs 16 0xa387a832a387a832a387a374a4979283a9828271213092838271327073407140))).map Grid.toRows)
private def box26369_15_gram63_run0 : Option (Grid 12) := box26369_15_gram63_run0Rows.map Grid.ofRows
private theorem box26369_15_gram63_run0_eq : (box26369_15_gram61_right.bind (run row26369Orientation.signs 16 0xa387a832a387a832a387a374a4979283a9828271213092838271327073407140)) = box26369_15_gram63_run0 := by decide +kernel

private theorem box26369_15_gram63_run : box26369_15_gram61_right.bind (run row26369Orientation.signs 16 0xa387a832a387a832a387a374a4979283a9828271213092838271327073407140) = box26369_15_gram63_run0 :=
  box26369_15_gram63_run0_eq

private def box26369_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram63_run0 0 0 0 7 (198459952293449) false).map Grid.toRows)
private def box26369_15_gram63_left : Option (Grid 12) := box26369_15_gram63_leftRows.map Grid.ofRows
private theorem box26369_15_gram63_left_eq : splitChild? row26369Orientation.signs box26369_15_gram63_run0 0 0 0 7 (198459952293449) false = box26369_15_gram63_left := by decide +kernel

private def box26369_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram63_run0 0 0 0 7 (198459952293449) true).map Grid.toRows)
private def box26369_15_gram63_right : Option (Grid 12) := box26369_15_gram63_rightRows.map Grid.ofRows
private theorem box26369_15_gram63_right_eq : splitChild? row26369Orientation.signs box26369_15_gram63_run0 0 0 0 7 (198459952293449) true = box26369_15_gram63_right := by decide +kernel

private def box26369_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram63_left.bind (run row26369Orientation.signs 15 0xa283a382a832827121404297a395927492838273a9324270327073407140))).map Grid.toRows)
private def box26369_15_gram64_run0 : Option (Grid 12) := box26369_15_gram64_run0Rows.map Grid.ofRows
private theorem box26369_15_gram64_run0_eq : (box26369_15_gram63_left.bind (run row26369Orientation.signs 15 0xa283a382a832827121404297a395927492838273a9324270327073407140)) = box26369_15_gram64_run0 := by decide +kernel

private theorem box26369_15_gram64_run : box26369_15_gram63_left.bind (run row26369Orientation.signs 15 0xa283a382a832827121404297a395927492838273a9324270327073407140) = box26369_15_gram64_run0 :=
  box26369_15_gram64_run0_eq

def box26369_15_gram64 : Tree 12 := .close 15 0xa283a382a832827121404297a395927492838273a9324270327073407140
private theorem box26369_15_gram64_checked : box26369_15_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram64_run (by decide +kernel)

private def box26369_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram63_right.bind (run row26369Orientation.signs 13 0x95a3a953a932a387a3959274a932a83282714270327073407140))).map Grid.toRows)
private def box26369_15_gram65_run0 : Option (Grid 12) := box26369_15_gram65_run0Rows.map Grid.ofRows
private theorem box26369_15_gram65_run0_eq : (box26369_15_gram63_right.bind (run row26369Orientation.signs 13 0x95a3a953a932a387a3959274a932a83282714270327073407140)) = box26369_15_gram65_run0 := by decide +kernel

private theorem box26369_15_gram65_run : box26369_15_gram63_right.bind (run row26369Orientation.signs 13 0x95a3a953a932a387a3959274a932a83282714270327073407140) = box26369_15_gram65_run0 :=
  box26369_15_gram65_run0_eq

def box26369_15_gram65 : Tree 12 := .close 13 0x95a3a953a932a387a3959274a932a83282714270327073407140
private theorem box26369_15_gram65_checked : box26369_15_gram65.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram65_run (by decide +kernel)

def box26369_15_gram63 : Tree 12 := .split 16 0xa387a832a387a832a387a374a4979283a9828271213092838271327073407140 0 7 (198459952293449) box26369_15_gram64 box26369_15_gram65
private theorem box26369_15_gram63_checked : box26369_15_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram63_run box26369_15_gram63_left_eq box26369_15_gram63_right_eq box26369_15_gram64_checked box26369_15_gram65_checked

def box26369_15_gram61 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-97309804089542) box26369_15_gram62 box26369_15_gram63
private theorem box26369_15_gram61_checked : box26369_15_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram61_run box26369_15_gram61_left_eq box26369_15_gram61_right_eq box26369_15_gram62_checked box26369_15_gram63_checked

def box26369_15_gram57 : Tree 12 := .split 1 0xa497 0 7 (187221046937459) box26369_15_gram58 box26369_15_gram61
private theorem box26369_15_gram57_checked : box26369_15_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram57_run box26369_15_gram57_left_eq box26369_15_gram57_right_eq box26369_15_gram58_checked box26369_15_gram61_checked

private theorem box26369_15_gram66_run : box26369_15_gram56_right.bind (run row26369Orientation.signs 0 0x0) = box26369_15_gram56_right :=
  run_from_zero row26369Orientation.signs 0 box26369_15_gram56_right

private def box26369_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram56_right 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box26369_15_gram66_left : Option (Grid 12) := box26369_15_gram66_leftRows.map Grid.ofRows
private theorem box26369_15_gram66_left_eq : splitChild? row26369Orientation.signs box26369_15_gram56_right 0 0 0 7 (187221046937459) false = box26369_15_gram66_left := by decide +kernel

private def box26369_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram56_right 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box26369_15_gram66_right : Option (Grid 12) := box26369_15_gram66_rightRows.map Grid.ofRows
private theorem box26369_15_gram66_right_eq : splitChild? row26369Orientation.signs box26369_15_gram56_right 0 0 0 7 (187221046937459) true = box26369_15_gram66_right := by decide +kernel

private def box26369_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram66_left.bind (run row26369Orientation.signs 6 0x807332707340734171407130))).map Grid.toRows)
private def box26369_15_gram67_run0 : Option (Grid 12) := box26369_15_gram67_run0Rows.map Grid.ofRows
private theorem box26369_15_gram67_run0_eq : (box26369_15_gram66_left.bind (run row26369Orientation.signs 6 0x807332707340734171407130)) = box26369_15_gram67_run0 := by decide +kernel

private theorem box26369_15_gram67_run : box26369_15_gram66_left.bind (run row26369Orientation.signs 6 0x807332707340734171407130) = box26369_15_gram67_run0 :=
  box26369_15_gram67_run0_eq

private def box26369_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram67_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box26369_15_gram67_left : Option (Grid 12) := box26369_15_gram67_leftRows.map Grid.ofRows
private theorem box26369_15_gram67_left_eq : splitChild? row26369Orientation.signs box26369_15_gram67_run0 0 0 4 7 (-52354182665582) false = box26369_15_gram67_left := by decide +kernel

private def box26369_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram67_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box26369_15_gram67_right : Option (Grid 12) := box26369_15_gram67_rightRows.map Grid.ofRows
private theorem box26369_15_gram67_right_eq : splitChild? row26369Orientation.signs box26369_15_gram67_run0 0 0 4 7 (-52354182665582) true = box26369_15_gram67_right := by decide +kernel

private def box26369_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram67_left.bind (run row26369Orientation.signs 5 0xa3742130a497a3877340))).map Grid.toRows)
private def box26369_15_gram68_run0 : Option (Grid 12) := box26369_15_gram68_run0Rows.map Grid.ofRows
private theorem box26369_15_gram68_run0_eq : (box26369_15_gram67_left.bind (run row26369Orientation.signs 5 0xa3742130a497a3877340)) = box26369_15_gram68_run0 := by decide +kernel

private theorem box26369_15_gram68_run : box26369_15_gram67_left.bind (run row26369Orientation.signs 5 0xa3742130a497a3877340) = box26369_15_gram68_run0 :=
  box26369_15_gram68_run0_eq

private def box26369_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram68_run0 0 0 0 7 (175982141581469) false).map Grid.toRows)
private def box26369_15_gram68_left : Option (Grid 12) := box26369_15_gram68_leftRows.map Grid.ofRows
private theorem box26369_15_gram68_left_eq : splitChild? row26369Orientation.signs box26369_15_gram68_run0 0 0 0 7 (175982141581469) false = box26369_15_gram68_left := by decide +kernel

private def box26369_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram68_run0 0 0 0 7 (175982141581469) true).map Grid.toRows)
private def box26369_15_gram68_right : Option (Grid 12) := box26369_15_gram68_rightRows.map Grid.ofRows
private theorem box26369_15_gram68_right_eq : splitChild? row26369Orientation.signs box26369_15_gram68_run0 0 0 0 7 (175982141581469) true = box26369_15_gram68_right := by decide +kernel

private def box26369_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram68_left.bind (run row26369Orientation.signs 23 0xa951a9409140a4309130a387a187a087a174a07490749072a832a497a3959283a47382738073a932327073407140))).map Grid.toRows)
private def box26369_15_gram69_run0 : Option (Grid 12) := box26369_15_gram69_run0Rows.map Grid.ofRows
private theorem box26369_15_gram69_run0_eq : (box26369_15_gram68_left.bind (run row26369Orientation.signs 23 0xa951a9409140a4309130a387a187a087a174a07490749072a832a497a3959283a47382738073a932327073407140)) = box26369_15_gram69_run0 := by decide +kernel

private theorem box26369_15_gram69_run : box26369_15_gram68_left.bind (run row26369Orientation.signs 23 0xa951a9409140a4309130a387a187a087a174a07490749072a832a497a3959283a47382738073a932327073407140) = box26369_15_gram69_run0 :=
  box26369_15_gram69_run0_eq

def box26369_15_gram69 : Tree 12 := .close 23 0xa951a9409140a4309130a387a187a087a174a07490749072a832a497a3959283a47382738073a932327073407140
private theorem box26369_15_gram69_checked : box26369_15_gram69.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram69_run (by decide +kernel)

private def box26369_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram68_right.bind (run row26369Orientation.signs 14 0xa387a395a932a832a387a39592838273a932a8328271327073407140))).map Grid.toRows)
private def box26369_15_gram70_run0 : Option (Grid 12) := box26369_15_gram70_run0Rows.map Grid.ofRows
private theorem box26369_15_gram70_run0_eq : (box26369_15_gram68_right.bind (run row26369Orientation.signs 14 0xa387a395a932a832a387a39592838273a932a8328271327073407140)) = box26369_15_gram70_run0 := by decide +kernel

private theorem box26369_15_gram70_run : box26369_15_gram68_right.bind (run row26369Orientation.signs 14 0xa387a395a932a832a387a39592838273a932a8328271327073407140) = box26369_15_gram70_run0 :=
  box26369_15_gram70_run0_eq

def box26369_15_gram70 : Tree 12 := .close 14 0xa387a395a932a832a387a39592838273a932a8328271327073407140
private theorem box26369_15_gram70_checked : box26369_15_gram70.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram70_run (by decide +kernel)

def box26369_15_gram68 : Tree 12 := .split 5 0xa3742130a497a3877340 0 7 (175982141581469) box26369_15_gram69 box26369_15_gram70
private theorem box26369_15_gram68_checked : box26369_15_gram68.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram68_run box26369_15_gram68_left_eq box26369_15_gram68_right_eq box26369_15_gram69_checked box26369_15_gram70_checked

private def box26369_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram67_right.bind (run row26369Orientation.signs 32 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a15491904190319130a08791a5a387a187a395a9829072a83282712180a387a395a98280728271218082709274217490748043a372807284714271427073407140))).map Grid.toRows)
private def box26369_15_gram71_run0 : Option (Grid 12) := box26369_15_gram71_run0Rows.map Grid.ofRows
private theorem box26369_15_gram71_run0_eq : (box26369_15_gram67_right.bind (run row26369Orientation.signs 32 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a15491904190319130a08791a5a387a187a395a9829072a83282712180a387a395a98280728271218082709274217490748043a372807284714271427073407140)) = box26369_15_gram71_run0 := by decide +kernel

private def box26369_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram71_run0.bind (run row26369Orientation.signs 23 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a1))).map Grid.toRows)
private def box26369_15_gram71_run32 : Option (Grid 12) := box26369_15_gram71_run32Rows.map Grid.ofRows
private theorem box26369_15_gram71_run32_eq : (box26369_15_gram71_run0.bind (run row26369Orientation.signs 23 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a1)) = box26369_15_gram71_run32 := by decide +kernel

private theorem box26369_15_gram71_run : box26369_15_gram67_right.bind (run row26369Orientation.signs 55 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a15491904190319130a08791a5a387a187a395a9829072a83282712180a387a395a98280728271218082709274217490748043a372807284714271427073407140) = box26369_15_gram71_run32 :=
  run_from_eq row26369Orientation.signs 32 23 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a15491904190319130a08791a5a387a187a395a9829072a83282712180a387a395a98280728271218082709274217490748043a372807284714271427073407140 box26369_15_gram71_run0_eq (box26369_15_gram71_run32_eq)

def box26369_15_gram71 : Tree 12 := .close 55 0x3287829552a38593853252a0934085a75297a087a395a074a951a451754190415041913091a5a195a982a83250a15491904190319130a08791a5a387a187a395a9829072a83282712180a387a395a98280728271218082709274217490748043a372807284714271427073407140
private theorem box26369_15_gram71_checked : box26369_15_gram71.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram71_run (by decide +kernel)

def box26369_15_gram67 : Tree 12 := .split 6 0x807332707340734171407130 4 7 (-52354182665582) box26369_15_gram68 box26369_15_gram71
private theorem box26369_15_gram67_checked : box26369_15_gram67.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box26369_15_gram67_run box26369_15_gram67_left_eq box26369_15_gram67_right_eq box26369_15_gram68_checked box26369_15_gram71_checked

private def box26369_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram66_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320))).map Grid.toRows)
private def box26369_15_gram72_run0 : Option (Grid 12) := box26369_15_gram72_run0Rows.map Grid.ofRows
private theorem box26369_15_gram72_run0_eq : (box26369_15_gram66_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320)) = box26369_15_gram72_run0 := by decide +kernel

private theorem box26369_15_gram72_run : box26369_15_gram66_right.bind (run row26369Orientation.signs 9 0x928382712130827332707340714071307320) = box26369_15_gram72_run0 :=
  box26369_15_gram72_run0_eq

private def box26369_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram72_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box26369_15_gram72_left : Option (Grid 12) := box26369_15_gram72_leftRows.map Grid.ofRows
private theorem box26369_15_gram72_left_eq : splitChild? row26369Orientation.signs box26369_15_gram72_run0 0 0 4 7 (-52354182665582) false = box26369_15_gram72_left := by decide +kernel

private def box26369_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_15_gram72_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box26369_15_gram72_right : Option (Grid 12) := box26369_15_gram72_rightRows.map Grid.ofRows
private theorem box26369_15_gram72_right_eq : splitChild? row26369Orientation.signs box26369_15_gram72_run0 0 0 4 7 (-52354182665582) true = box26369_15_gram72_right := by decide +kernel

private def box26369_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram72_left.bind (run row26369Orientation.signs 25 0xa051a07450a3a043a471a051a497a387a187a395a074a982a832a497a387a395a3749283a98282712130a497327073407140))).map Grid.toRows)
private def box26369_15_gram73_run0 : Option (Grid 12) := box26369_15_gram73_run0Rows.map Grid.ofRows
private theorem box26369_15_gram73_run0_eq : (box26369_15_gram72_left.bind (run row26369Orientation.signs 25 0xa051a07450a3a043a471a051a497a387a187a395a074a982a832a497a387a395a3749283a98282712130a497327073407140)) = box26369_15_gram73_run0 := by decide +kernel

private theorem box26369_15_gram73_run : box26369_15_gram72_left.bind (run row26369Orientation.signs 25 0xa051a07450a3a043a471a051a497a387a187a395a074a982a832a497a387a395a3749283a98282712130a497327073407140) = box26369_15_gram73_run0 :=
  box26369_15_gram73_run0_eq

def box26369_15_gram73 : Tree 12 := .close 25 0xa051a07450a3a043a471a051a497a387a187a395a074a982a832a497a387a395a3749283a98282712130a497327073407140
private theorem box26369_15_gram73_checked : box26369_15_gram73.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram72_left = true :=
  Tree.checkToFrom_close_eq box26369_15_gram73_run (by decide +kernel)

private def box26369_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram72_right.bind (run row26369Orientation.signs 32 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a43084a791a5a971a051a430a387a187a087a395a0748043a9828072a832a47182712130a497a387a187a39592748073a982a872a372847182714270327073407140))).map Grid.toRows)
private def box26369_15_gram74_run0 : Option (Grid 12) := box26369_15_gram74_run0Rows.map Grid.ofRows
private theorem box26369_15_gram74_run0_eq : (box26369_15_gram72_right.bind (run row26369Orientation.signs 32 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a43084a791a5a971a051a430a387a187a087a395a0748043a9828072a832a47182712130a497a387a187a39592748073a982a872a372847182714270327073407140)) = box26369_15_gram74_run0 := by decide +kernel

private def box26369_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram74_run0.bind (run row26369Orientation.signs 32 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a430))).map Grid.toRows)
private def box26369_15_gram74_run32 : Option (Grid 12) := box26369_15_gram74_run32Rows.map Grid.ofRows
private theorem box26369_15_gram74_run32_eq : (box26369_15_gram74_run0.bind (run row26369Orientation.signs 32 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a430)) = box26369_15_gram74_run32 := by decide +kernel

private def box26369_15_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_15_gram74_run32.bind (run row26369Orientation.signs 8 0x20878295928552a3a283804385a2a832))).map Grid.toRows)
private def box26369_15_gram74_run64 : Option (Grid 12) := box26369_15_gram74_run64Rows.map Grid.ofRows
private theorem box26369_15_gram74_run64_eq : (box26369_15_gram74_run32.bind (run row26369Orientation.signs 8 0x20878295928552a3a283804385a2a832)) = box26369_15_gram74_run64 := by decide +kernel

private theorem box26369_15_gram74_run : box26369_15_gram72_right.bind (run row26369Orientation.signs 72 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a43084a791a5a971a051a430a387a187a087a395a0748043a9828072a832a47182712130a497a387a187a39592748073a982a872a372847182714270327073407140) = box26369_15_gram74_run64 :=
  run_from_eq row26369Orientation.signs 32 40 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a43084a791a5a971a051a430a387a187a087a395a0748043a9828072a832a47182712130a497a387a187a39592748073a982a872a372847182714270327073407140 box26369_15_gram74_run0_eq (run_from_eq row26369Orientation.signs 32 8 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a430 box26369_15_gram74_run32_eq (box26369_15_gram74_run64_eq))

def box26369_15_gram74 : Tree 12 := .close 72 0x20878295928552a3a283804385a2a8328271213085a784a7a395329552a3a98292818271a45152a02180753091a5a395a19585938043a98280728271854150412180843084a78043a83250a15491a43084a791a5a971a051a430a387a187a087a395a0748043a9828072a832a47182712130a497a387a187a39592748073a982a872a372847182714270327073407140
private theorem box26369_15_gram74_checked : box26369_15_gram74.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box26369_15_gram74_run (by decide +kernel)

def box26369_15_gram72 : Tree 12 := .split 9 0x928382712130827332707340714071307320 4 7 (-52354182665582) box26369_15_gram73 box26369_15_gram74
private theorem box26369_15_gram72_checked : box26369_15_gram72.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram72_run box26369_15_gram72_left_eq box26369_15_gram72_right_eq box26369_15_gram73_checked box26369_15_gram74_checked

def box26369_15_gram66 : Tree 12 := .split 0 0x0 0 7 (187221046937459) box26369_15_gram67 box26369_15_gram72
private theorem box26369_15_gram66_checked : box26369_15_gram66.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram66_run box26369_15_gram66_left_eq box26369_15_gram66_right_eq box26369_15_gram67_checked box26369_15_gram72_checked

def box26369_15_gram56 : Tree 12 := .split 1 0x7320 4 7 (-74831993377562) box26369_15_gram57 box26369_15_gram66
private theorem box26369_15_gram56_checked : box26369_15_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram56_run box26369_15_gram56_left_eq box26369_15_gram56_right_eq box26369_15_gram57_checked box26369_15_gram66_checked

def box26369_15_gram38 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box26369_15_gram39 box26369_15_gram56
private theorem box26369_15_gram38_checked : box26369_15_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram38_run box26369_15_gram38_left_eq box26369_15_gram38_right_eq box26369_15_gram39_checked box26369_15_gram56_checked

def box26369_15_gram28 : Tree 12 := .split 0 0x0 4 7 (-119787614801521) box26369_15_gram29 box26369_15_gram38
theorem box26369_15_gram28_checked : box26369_15_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_15_gram28_run box26369_15_gram28_left_eq box26369_15_gram28_right_eq box26369_15_gram29_checked box26369_15_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

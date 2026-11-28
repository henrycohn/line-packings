module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10541_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10541_4_start : Option (Grid 12) := box10541_4_startRows.map Grid.ofRows
private theorem box10541_4_start_eq : (some (angleStart row10541Pattern row10541Cuts (205265626766245, 205635062673177))) = box10541_4_start := by decide +kernel

private def box10541_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_start.bind (run row10541Orientation.signs 15 0x3210213032107083213032102130321087a321303210a38787a3a0832130))).map Grid.toRows)
private def box10541_4_gram0_run0 : Option (Grid 12) := box10541_4_gram0_run0Rows.map Grid.ofRows
private theorem box10541_4_gram0_run0_eq : (box10541_4_start.bind (run row10541Orientation.signs 15 0x3210213032107083213032102130321087a321303210a38787a3a0832130)) = box10541_4_gram0_run0 := by decide +kernel

private theorem box10541_4_gram0_run : box10541_4_start.bind (run row10541Orientation.signs 15 0x3210213032107083213032102130321087a321303210a38787a3a0832130) = box10541_4_gram0_run0 :=
  box10541_4_gram0_run0_eq

private def box10541_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box10541_4_gram0_left : Option (Grid 12) := box10541_4_gram0_leftRows.map Grid.ofRows
private theorem box10541_4_gram0_left_eq : splitChild? row10541Orientation.signs box10541_4_gram0_run0 0 0 3 6 (111770001300543) false = box10541_4_gram0_left := by decide +kernel

private def box10541_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box10541_4_gram0_right : Option (Grid 12) := box10541_4_gram0_rightRows.map Grid.ofRows
private theorem box10541_4_gram0_right_eq : splitChild? row10541Orientation.signs box10541_4_gram0_run0 0 0 3 6 (111770001300543) true = box10541_4_gram0_right := by decide +kernel

private def box10541_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram0_left.bind (run row10541Orientation.signs 11 0x40314380431040314310438040314380431040314380))).map Grid.toRows)
private def box10541_4_gram1_run0 : Option (Grid 12) := box10541_4_gram1_run0Rows.map Grid.ofRows
private theorem box10541_4_gram1_run0_eq : (box10541_4_gram0_left.bind (run row10541Orientation.signs 11 0x40314380431040314310438040314380431040314380)) = box10541_4_gram1_run0 := by decide +kernel

private theorem box10541_4_gram1_run : box10541_4_gram0_left.bind (run row10541Orientation.signs 11 0x40314380431040314310438040314380431040314380) = box10541_4_gram1_run0 :=
  box10541_4_gram1_run0_eq

private def box10541_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram1_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box10541_4_gram1_left : Option (Grid 12) := box10541_4_gram1_leftRows.map Grid.ofRows
private theorem box10541_4_gram1_left_eq : splitChild? row10541Orientation.signs box10541_4_gram1_run0 0 0 4 6 (-111770001300544) false = box10541_4_gram1_left := by decide +kernel

private def box10541_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram1_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box10541_4_gram1_right : Option (Grid 12) := box10541_4_gram1_rightRows.map Grid.ofRows
private theorem box10541_4_gram1_right_eq : splitChild? row10541Orientation.signs box10541_4_gram1_run0 0 0 4 6 (-111770001300544) true = box10541_4_gram1_right := by decide +kernel

private theorem box10541_4_gram2_run : box10541_4_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram1_left

private def box10541_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram1_left 0 0 3 4 (91021475471103) false).map Grid.toRows)
private def box10541_4_gram2_left : Option (Grid 12) := box10541_4_gram2_leftRows.map Grid.ofRows
private theorem box10541_4_gram2_left_eq : splitChild? row10541Orientation.signs box10541_4_gram1_left 0 0 3 4 (91021475471103) false = box10541_4_gram2_left := by decide +kernel

private def box10541_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram1_left 0 0 3 4 (91021475471103) true).map Grid.toRows)
private def box10541_4_gram2_right : Option (Grid 12) := box10541_4_gram2_rightRows.map Grid.ofRows
private theorem box10541_4_gram2_right_eq : splitChild? row10541Orientation.signs box10541_4_gram1_left 0 0 3 4 (91021475471103) true = box10541_4_gram2_right := by decide +kernel

private def box10541_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram2_left.bind (run row10541Orientation.signs 8 0x74304031438040314380814393414031))).map Grid.toRows)
private def box10541_4_gram3_run0 : Option (Grid 12) := box10541_4_gram3_run0Rows.map Grid.ofRows
private theorem box10541_4_gram3_run0_eq : (box10541_4_gram2_left.bind (run row10541Orientation.signs 8 0x74304031438040314380814393414031)) = box10541_4_gram3_run0 := by decide +kernel

private theorem box10541_4_gram3_run : box10541_4_gram2_left.bind (run row10541Orientation.signs 8 0x74304031438040314380814393414031) = box10541_4_gram3_run0 :=
  box10541_4_gram3_run0_eq

private def box10541_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram3_run0 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box10541_4_gram3_left : Option (Grid 12) := box10541_4_gram3_leftRows.map Grid.ofRows
private theorem box10541_4_gram3_left_eq : splitChild? row10541Orientation.signs box10541_4_gram3_run0 0 0 3 6 (64837470614226) false = box10541_4_gram3_left := by decide +kernel

private def box10541_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram3_run0 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box10541_4_gram3_right : Option (Grid 12) := box10541_4_gram3_rightRows.map Grid.ofRows
private theorem box10541_4_gram3_right_eq : splitChild? row10541Orientation.signs box10541_4_gram3_run0 0 0 3 6 (64837470614226) true = box10541_4_gram3_right := by decide +kernel

private def box10541_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram3_left.bind (run row10541Orientation.signs 2 0x61736032))).map Grid.toRows)
private def box10541_4_gram4_run0 : Option (Grid 12) := box10541_4_gram4_run0Rows.map Grid.ofRows
private theorem box10541_4_gram4_run0_eq : (box10541_4_gram3_left.bind (run row10541Orientation.signs 2 0x61736032)) = box10541_4_gram4_run0 := by decide +kernel

private theorem box10541_4_gram4_run : box10541_4_gram3_left.bind (run row10541Orientation.signs 2 0x61736032) = box10541_4_gram4_run0 :=
  box10541_4_gram4_run0_eq

private def box10541_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram4_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram4_left : Option (Grid 12) := box10541_4_gram4_leftRows.map Grid.ofRows
private theorem box10541_4_gram4_left_eq : splitChild? row10541Orientation.signs box10541_4_gram4_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram4_left := by decide +kernel

private def box10541_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram4_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram4_right : Option (Grid 12) := box10541_4_gram4_rightRows.map Grid.ofRows
private theorem box10541_4_gram4_right_eq : splitChild? row10541Orientation.signs box10541_4_gram4_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram4_right := by decide +kernel

private def box10541_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_4_gram5_run0 : Option (Grid 12) := box10541_4_gram5_run0Rows.map Grid.ofRows
private theorem box10541_4_gram5_run0_eq : (box10541_4_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_4_gram5_run0 := by decide +kernel

private theorem box10541_4_gram5_run : box10541_4_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_4_gram5_run0 :=
  box10541_4_gram5_run0_eq

private def box10541_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram5_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box10541_4_gram5_left : Option (Grid 12) := box10541_4_gram5_leftRows.map Grid.ofRows
private theorem box10541_4_gram5_left_eq : splitChild? row10541Orientation.signs box10541_4_gram5_run0 0 0 3 6 (41371205271068) false = box10541_4_gram5_left := by decide +kernel

private def box10541_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram5_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box10541_4_gram5_right : Option (Grid 12) := box10541_4_gram5_rightRows.map Grid.ofRows
private theorem box10541_4_gram5_right_eq : splitChild? row10541Orientation.signs box10541_4_gram5_run0 0 0 3 6 (41371205271068) true = box10541_4_gram5_right := by decide +kernel

private def box10541_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram5_left.bind (run row10541Orientation.signs 14 0x10636143604340314396937697646183743043969376867370636043))).map Grid.toRows)
private def box10541_4_gram6_run0 : Option (Grid 12) := box10541_4_gram6_run0Rows.map Grid.ofRows
private theorem box10541_4_gram6_run0_eq : (box10541_4_gram5_left.bind (run row10541Orientation.signs 14 0x10636143604340314396937697646183743043969376867370636043)) = box10541_4_gram6_run0 := by decide +kernel

private theorem box10541_4_gram6_run : box10541_4_gram5_left.bind (run row10541Orientation.signs 14 0x10636143604340314396937697646183743043969376867370636043) = box10541_4_gram6_run0 :=
  box10541_4_gram6_run0_eq

def box10541_4_gram6 : Tree 12 := .close 14 0x10636143604340314396937697646183743043969376867370636043
private theorem box10541_4_gram6_checked : box10541_4_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram6_run (by decide +kernel)

private def box10541_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram5_right.bind (run row10541Orientation.signs 3 0x743070636043))).map Grid.toRows)
private def box10541_4_gram7_run0 : Option (Grid 12) := box10541_4_gram7_run0Rows.map Grid.ofRows
private theorem box10541_4_gram7_run0_eq : (box10541_4_gram5_right.bind (run row10541Orientation.signs 3 0x743070636043)) = box10541_4_gram7_run0 := by decide +kernel

private theorem box10541_4_gram7_run : box10541_4_gram5_right.bind (run row10541Orientation.signs 3 0x743070636043) = box10541_4_gram7_run0 :=
  box10541_4_gram7_run0_eq

private def box10541_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram7_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box10541_4_gram7_left : Option (Grid 12) := box10541_4_gram7_leftRows.map Grid.ofRows
private theorem box10541_4_gram7_left_eq : splitChild? row10541Orientation.signs box10541_4_gram7_run0 0 0 4 6 (-182168797330019) false = box10541_4_gram7_left := by decide +kernel

private def box10541_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram7_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box10541_4_gram7_right : Option (Grid 12) := box10541_4_gram7_rightRows.map Grid.ofRows
private theorem box10541_4_gram7_right_eq : splitChild? row10541Orientation.signs box10541_4_gram7_run0 0 0 4 6 (-182168797330019) true = box10541_4_gram7_right := by decide +kernel

private def box10541_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram7_left.bind (run row10541Orientation.signs 12 0x43969376938497614396937698a461a4a694a194a9649764))).map Grid.toRows)
private def box10541_4_gram8_run0 : Option (Grid 12) := box10541_4_gram8_run0Rows.map Grid.ofRows
private theorem box10541_4_gram8_run0_eq : (box10541_4_gram7_left.bind (run row10541Orientation.signs 12 0x43969376938497614396937698a461a4a694a194a9649764)) = box10541_4_gram8_run0 := by decide +kernel

private theorem box10541_4_gram8_run : box10541_4_gram7_left.bind (run row10541Orientation.signs 12 0x43969376938497614396937698a461a4a694a194a9649764) = box10541_4_gram8_run0 :=
  box10541_4_gram8_run0_eq

def box10541_4_gram8 : Tree 12 := .close 12 0x43969376938497614396937698a461a4a694a194a9649764
private theorem box10541_4_gram8_checked : box10541_4_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram8_run (by decide +kernel)

private def box10541_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364))).map Grid.toRows)
private def box10541_4_gram9_run0 : Option (Grid 12) := box10541_4_gram9_run0Rows.map Grid.ofRows
private theorem box10541_4_gram9_run0_eq : (box10541_4_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364)) = box10541_4_gram9_run0 := by decide +kernel

private theorem box10541_4_gram9_run : box10541_4_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364) = box10541_4_gram9_run0 :=
  box10541_4_gram9_run0_eq

def box10541_4_gram9 : Tree 12 := .close 3 0x937697649364
private theorem box10541_4_gram9_checked : box10541_4_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram9_run (by decide +kernel)

def box10541_4_gram7 : Tree 12 := .split 3 0x743070636043 4 6 (-182168797330019) box10541_4_gram8 box10541_4_gram9
private theorem box10541_4_gram7_checked : box10541_4_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram7_run box10541_4_gram7_left_eq box10541_4_gram7_right_eq box10541_4_gram8_checked box10541_4_gram9_checked

def box10541_4_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 6 (41371205271068) box10541_4_gram6 box10541_4_gram7
private theorem box10541_4_gram5_checked : box10541_4_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram5_run box10541_4_gram5_left_eq box10541_4_gram5_right_eq box10541_4_gram6_checked box10541_4_gram7_checked

private def box10541_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram4_right.bind (run row10541Orientation.signs 30 0x92639362927192312140213072a872634263823132402130421032102140823021304263324042104263213093764276976472633260743070636043))).map Grid.toRows)
private def box10541_4_gram10_run0 : Option (Grid 12) := box10541_4_gram10_run0Rows.map Grid.ofRows
private theorem box10541_4_gram10_run0_eq : (box10541_4_gram4_right.bind (run row10541Orientation.signs 30 0x92639362927192312140213072a872634263823132402130421032102140823021304263324042104263213093764276976472633260743070636043)) = box10541_4_gram10_run0 := by decide +kernel

private theorem box10541_4_gram10_run : box10541_4_gram4_right.bind (run row10541Orientation.signs 30 0x92639362927192312140213072a872634263823132402130421032102140823021304263324042104263213093764276976472633260743070636043) = box10541_4_gram10_run0 :=
  box10541_4_gram10_run0_eq

def box10541_4_gram10 : Tree 12 := .close 30 0x92639362927192312140213072a872634263823132402130421032102140823021304263324042104263213093764276976472633260743070636043
private theorem box10541_4_gram10_checked : box10541_4_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram10_run (by decide +kernel)

def box10541_4_gram4 : Tree 12 := .split 2 0x61736032 4 6 (-158702531986861) box10541_4_gram5 box10541_4_gram10
private theorem box10541_4_gram4_checked : box10541_4_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram4_run box10541_4_gram4_left_eq box10541_4_gram4_right_eq box10541_4_gram5_checked box10541_4_gram10_checked

private theorem box10541_4_gram11_run : box10541_4_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram3_right

private def box10541_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram3_right 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram11_left : Option (Grid 12) := box10541_4_gram11_leftRows.map Grid.ofRows
private theorem box10541_4_gram11_left_eq : splitChild? row10541Orientation.signs box10541_4_gram3_right 0 0 4 6 (-158702531986861) false = box10541_4_gram11_left := by decide +kernel

private def box10541_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram3_right 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram11_right : Option (Grid 12) := box10541_4_gram11_rightRows.map Grid.ofRows
private theorem box10541_4_gram11_right_eq : splitChild? row10541Orientation.signs box10541_4_gram3_right 0 0 4 6 (-158702531986861) true = box10541_4_gram11_right := by decide +kernel

private def box10541_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694))).map Grid.toRows)
private def box10541_4_gram12_run0 : Option (Grid 12) := box10541_4_gram12_run0Rows.map Grid.ofRows
private theorem box10541_4_gram12_run0_eq : (box10541_4_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694)) = box10541_4_gram12_run0 := by decide +kernel

private theorem box10541_4_gram12_run : box10541_4_gram11_left.bind (run row10541Orientation.signs 2 0x7496a694) = box10541_4_gram12_run0 :=
  box10541_4_gram12_run0_eq

private def box10541_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram12_run0 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box10541_4_gram12_left : Option (Grid 12) := box10541_4_gram12_leftRows.map Grid.ofRows
private theorem box10541_4_gram12_left_eq : splitChild? row10541Orientation.signs box10541_4_gram12_run0 0 0 3 6 (88303735957384) false = box10541_4_gram12_left := by decide +kernel

private def box10541_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram12_run0 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box10541_4_gram12_right : Option (Grid 12) := box10541_4_gram12_rightRows.map Grid.ofRows
private theorem box10541_4_gram12_right_eq : splitChild? row10541Orientation.signs box10541_4_gram12_run0 0 0 3 6 (88303735957384) true = box10541_4_gram12_right := by decide +kernel

private def box10541_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram12_left.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_4_gram13_run0 : Option (Grid 12) := box10541_4_gram13_run0Rows.map Grid.ofRows
private theorem box10541_4_gram13_run0_eq : (box10541_4_gram12_left.bind (run row10541Orientation.signs 1 0x7263)) = box10541_4_gram13_run0 := by decide +kernel

private theorem box10541_4_gram13_run : box10541_4_gram12_left.bind (run row10541Orientation.signs 1 0x7263) = box10541_4_gram13_run0 :=
  box10541_4_gram13_run0_eq

private def box10541_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram13_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box10541_4_gram13_left : Option (Grid 12) := box10541_4_gram13_leftRows.map Grid.ofRows
private theorem box10541_4_gram13_left_eq : splitChild? row10541Orientation.signs box10541_4_gram13_run0 0 0 4 6 (-182168797330019) false = box10541_4_gram13_left := by decide +kernel

private def box10541_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram13_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box10541_4_gram13_right : Option (Grid 12) := box10541_4_gram13_rightRows.map Grid.ofRows
private theorem box10541_4_gram13_right_eq : splitChild? row10541Orientation.signs box10541_4_gram13_run0 0 0 4 6 (-182168797330019) true = box10541_4_gram13_right := by decide +kernel

private def box10541_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram13_left.bind (run row10541Orientation.signs 18 0x9263936292313240213032104296219693769271976161a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_4_gram14_run0 : Option (Grid 12) := box10541_4_gram14_run0Rows.map Grid.ofRows
private theorem box10541_4_gram14_run0_eq : (box10541_4_gram13_left.bind (run row10541Orientation.signs 18 0x9263936292313240213032104296219693769271976161a4a194a96497647496a6946194)) = box10541_4_gram14_run0 := by decide +kernel

private theorem box10541_4_gram14_run : box10541_4_gram13_left.bind (run row10541Orientation.signs 18 0x9263936292313240213032104296219693769271976161a4a194a96497647496a6946194) = box10541_4_gram14_run0 :=
  box10541_4_gram14_run0_eq

def box10541_4_gram14 : Tree 12 := .close 18 0x9263936292313240213032104296219693769271976161a4a194a96497647496a6946194
private theorem box10541_4_gram14_checked : box10541_4_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram14_run (by decide +kernel)

private def box10541_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043))).map Grid.toRows)
private def box10541_4_gram15_run0 : Option (Grid 12) := box10541_4_gram15_run0Rows.map Grid.ofRows
private theorem box10541_4_gram15_run0_eq : (box10541_4_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043)) = box10541_4_gram15_run0 := by decide +kernel

private theorem box10541_4_gram15_run : box10541_4_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043) = box10541_4_gram15_run0 :=
  box10541_4_gram15_run0_eq

def box10541_4_gram15 : Tree 12 := .close 12 0x639493649362927197613260613061a4a194a96497646043
private theorem box10541_4_gram15_checked : box10541_4_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram15_run (by decide +kernel)

def box10541_4_gram13 : Tree 12 := .split 1 0x7263 4 6 (-182168797330019) box10541_4_gram14 box10541_4_gram15
private theorem box10541_4_gram13_checked : box10541_4_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram13_run box10541_4_gram13_left_eq box10541_4_gram13_right_eq box10541_4_gram14_checked box10541_4_gram15_checked

private def box10541_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram12_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_4_gram16_run0 : Option (Grid 12) := box10541_4_gram16_run0Rows.map Grid.ofRows
private theorem box10541_4_gram16_run0_eq : (box10541_4_gram12_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_4_gram16_run0 := by decide +kernel

private theorem box10541_4_gram16_run : box10541_4_gram12_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_4_gram16_run0 :=
  box10541_4_gram16_run0_eq

private def box10541_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram16_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box10541_4_gram16_left : Option (Grid 12) := box10541_4_gram16_leftRows.map Grid.ofRows
private theorem box10541_4_gram16_left_eq : splitChild? row10541Orientation.signs box10541_4_gram16_run0 0 0 4 6 (-182168797330019) false = box10541_4_gram16_left := by decide +kernel

private def box10541_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram16_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box10541_4_gram16_right : Option (Grid 12) := box10541_4_gram16_rightRows.map Grid.ofRows
private theorem box10541_4_gram16_right_eq : splitChild? row10541Orientation.signs box10541_4_gram16_run0 0 0 4 6 (-182168797330019) true = box10541_4_gram16_right := by decide +kernel

private def box10541_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram16_left.bind (run row10541Orientation.signs 20 0x908490626032927198313240213032104296219693769271976161a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_4_gram17_run0 : Option (Grid 12) := box10541_4_gram17_run0Rows.map Grid.ofRows
private theorem box10541_4_gram17_run0_eq : (box10541_4_gram16_left.bind (run row10541Orientation.signs 20 0x908490626032927198313240213032104296219693769271976161a4a194a96497647496a6946194)) = box10541_4_gram17_run0 := by decide +kernel

private theorem box10541_4_gram17_run : box10541_4_gram16_left.bind (run row10541Orientation.signs 20 0x908490626032927198313240213032104296219693769271976161a4a194a96497647496a6946194) = box10541_4_gram17_run0 :=
  box10541_4_gram17_run0_eq

def box10541_4_gram17 : Tree 12 := .close 20 0x908490626032927198313240213032104296219693769271976161a4a194a96497647496a6946194
private theorem box10541_4_gram17_checked : box10541_4_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram17_run (by decide +kernel)

private def box10541_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram16_right.bind (run row10541Orientation.signs 17 0x109393629062927197616130213072636043603232404296927161a4a194a9649764))).map Grid.toRows)
private def box10541_4_gram18_run0 : Option (Grid 12) := box10541_4_gram18_run0Rows.map Grid.ofRows
private theorem box10541_4_gram18_run0_eq : (box10541_4_gram16_right.bind (run row10541Orientation.signs 17 0x109393629062927197616130213072636043603232404296927161a4a194a9649764)) = box10541_4_gram18_run0 := by decide +kernel

private theorem box10541_4_gram18_run : box10541_4_gram16_right.bind (run row10541Orientation.signs 17 0x109393629062927197616130213072636043603232404296927161a4a194a9649764) = box10541_4_gram18_run0 :=
  box10541_4_gram18_run0_eq

def box10541_4_gram18 : Tree 12 := .close 17 0x109393629062927197616130213072636043603232404296927161a4a194a9649764
private theorem box10541_4_gram18_checked : box10541_4_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram18_run (by decide +kernel)

def box10541_4_gram16 : Tree 12 := .split 1 0x7263 4 6 (-182168797330019) box10541_4_gram17 box10541_4_gram18
private theorem box10541_4_gram16_checked : box10541_4_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram16_run box10541_4_gram16_left_eq box10541_4_gram16_right_eq box10541_4_gram17_checked box10541_4_gram18_checked

def box10541_4_gram12 : Tree 12 := .split 2 0x7496a694 3 6 (88303735957384) box10541_4_gram13 box10541_4_gram16
private theorem box10541_4_gram12_checked : box10541_4_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram12_run box10541_4_gram12_left_eq box10541_4_gram12_right_eq box10541_4_gram13_checked box10541_4_gram16_checked

private theorem box10541_4_gram19_run : box10541_4_gram11_right.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram11_right :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram11_right

private def box10541_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram11_right 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box10541_4_gram19_left : Option (Grid 12) := box10541_4_gram19_leftRows.map Grid.ofRows
private theorem box10541_4_gram19_left_eq : splitChild? row10541Orientation.signs box10541_4_gram11_right 0 0 3 6 (88303735957384) false = box10541_4_gram19_left := by decide +kernel

private def box10541_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram11_right 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box10541_4_gram19_right : Option (Grid 12) := box10541_4_gram19_rightRows.map Grid.ofRows
private theorem box10541_4_gram19_right_eq : splitChild? row10541Orientation.signs box10541_4_gram11_right 0 0 3 6 (88303735957384) true = box10541_4_gram19_right := by decide +kernel

private def box10541_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram19_left.bind (run row10541Orientation.signs 8 0x64939362927121309764726332606043))).map Grid.toRows)
private def box10541_4_gram20_run0 : Option (Grid 12) := box10541_4_gram20_run0Rows.map Grid.ofRows
private theorem box10541_4_gram20_run0_eq : (box10541_4_gram19_left.bind (run row10541Orientation.signs 8 0x64939362927121309764726332606043)) = box10541_4_gram20_run0 := by decide +kernel

private theorem box10541_4_gram20_run : box10541_4_gram19_left.bind (run row10541Orientation.signs 8 0x64939362927121309764726332606043) = box10541_4_gram20_run0 :=
  box10541_4_gram20_run0_eq

def box10541_4_gram20 : Tree 12 := .close 8 0x64939362927121309764726332606043
private theorem box10541_4_gram20_checked : box10541_4_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram20_run (by decide +kernel)

private def box10541_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram19_right.bind (run row10541Orientation.signs 14 0x91309310908493629062987192719761613060439764607374637263))).map Grid.toRows)
private def box10541_4_gram21_run0 : Option (Grid 12) := box10541_4_gram21_run0Rows.map Grid.ofRows
private theorem box10541_4_gram21_run0_eq : (box10541_4_gram19_right.bind (run row10541Orientation.signs 14 0x91309310908493629062987192719761613060439764607374637263)) = box10541_4_gram21_run0 := by decide +kernel

private theorem box10541_4_gram21_run : box10541_4_gram19_right.bind (run row10541Orientation.signs 14 0x91309310908493629062987192719761613060439764607374637263) = box10541_4_gram21_run0 :=
  box10541_4_gram21_run0_eq

def box10541_4_gram21 : Tree 12 := .close 14 0x91309310908493629062987192719761613060439764607374637263
private theorem box10541_4_gram21_checked : box10541_4_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram21_run (by decide +kernel)

def box10541_4_gram19 : Tree 12 := .split 0 0x0 3 6 (88303735957384) box10541_4_gram20 box10541_4_gram21
private theorem box10541_4_gram19_checked : box10541_4_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram19_run box10541_4_gram19_left_eq box10541_4_gram19_right_eq box10541_4_gram20_checked box10541_4_gram21_checked

def box10541_4_gram11 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box10541_4_gram12 box10541_4_gram19
private theorem box10541_4_gram11_checked : box10541_4_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram11_run box10541_4_gram11_left_eq box10541_4_gram11_right_eq box10541_4_gram12_checked box10541_4_gram19_checked

def box10541_4_gram3 : Tree 12 := .split 8 0x74304031438040314380814393414031 3 6 (64837470614226) box10541_4_gram4 box10541_4_gram11
private theorem box10541_4_gram3_checked : box10541_4_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram3_run box10541_4_gram3_left_eq box10541_4_gram3_right_eq box10541_4_gram4_checked box10541_4_gram11_checked

private def box10541_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031))).map Grid.toRows)
private def box10541_4_gram22_run0 : Option (Grid 12) := box10541_4_gram22_run0Rows.map Grid.ofRows
private theorem box10541_4_gram22_run0_eq : (box10541_4_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031)) = box10541_4_gram22_run0 := by decide +kernel

private theorem box10541_4_gram22_run : box10541_4_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031) = box10541_4_gram22_run0 :=
  box10541_4_gram22_run0_eq

private def box10541_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram22_run0 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box10541_4_gram22_left : Option (Grid 12) := box10541_4_gram22_leftRows.map Grid.ofRows
private theorem box10541_4_gram22_left_eq : splitChild? row10541Orientation.signs box10541_4_gram22_run0 0 0 3 6 (64837470614226) false = box10541_4_gram22_left := by decide +kernel

private def box10541_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram22_run0 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box10541_4_gram22_right : Option (Grid 12) := box10541_4_gram22_rightRows.map Grid.ofRows
private theorem box10541_4_gram22_right_eq : splitChild? row10541Orientation.signs box10541_4_gram22_run0 0 0 3 6 (64837470614226) true = box10541_4_gram22_right := by decide +kernel

private def box10541_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram22_left.bind (run row10541Orientation.signs 11 0x43108143a04390414031431086736173603240314310))).map Grid.toRows)
private def box10541_4_gram23_run0 : Option (Grid 12) := box10541_4_gram23_run0Rows.map Grid.ofRows
private theorem box10541_4_gram23_run0_eq : (box10541_4_gram22_left.bind (run row10541Orientation.signs 11 0x43108143a04390414031431086736173603240314310)) = box10541_4_gram23_run0 := by decide +kernel

private theorem box10541_4_gram23_run : box10541_4_gram22_left.bind (run row10541Orientation.signs 11 0x43108143a04390414031431086736173603240314310) = box10541_4_gram23_run0 :=
  box10541_4_gram23_run0_eq

private def box10541_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram23_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram23_left : Option (Grid 12) := box10541_4_gram23_leftRows.map Grid.ofRows
private theorem box10541_4_gram23_left_eq : splitChild? row10541Orientation.signs box10541_4_gram23_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram23_left := by decide +kernel

private def box10541_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram23_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram23_right : Option (Grid 12) := box10541_4_gram23_rightRows.map Grid.ofRows
private theorem box10541_4_gram23_right_eq : splitChild? row10541Orientation.signs box10541_4_gram23_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram23_right := by decide +kernel

private def box10541_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram23_left.bind (run row10541Orientation.signs 13 0x81636143634161406183604360a88694a04198a4a194a964a694))).map Grid.toRows)
private def box10541_4_gram24_run0 : Option (Grid 12) := box10541_4_gram24_run0Rows.map Grid.ofRows
private theorem box10541_4_gram24_run0_eq : (box10541_4_gram23_left.bind (run row10541Orientation.signs 13 0x81636143634161406183604360a88694a04198a4a194a964a694)) = box10541_4_gram24_run0 := by decide +kernel

private theorem box10541_4_gram24_run : box10541_4_gram23_left.bind (run row10541Orientation.signs 13 0x81636143634161406183604360a88694a04198a4a194a964a694) = box10541_4_gram24_run0 :=
  box10541_4_gram24_run0_eq

def box10541_4_gram24 : Tree 12 := .close 13 0x81636143634161406183604360a88694a04198a4a194a964a694
private theorem box10541_4_gram24_checked : box10541_4_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram24_run (by decide +kernel)

private def box10541_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341726061406043))).map Grid.toRows)
private def box10541_4_gram25_run0 : Option (Grid 12) := box10541_4_gram25_run0Rows.map Grid.ofRows
private theorem box10541_4_gram25_run0_eq : (box10541_4_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341726061406043)) = box10541_4_gram25_run0 := by decide +kernel

private theorem box10541_4_gram25_run : box10541_4_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341726061406043) = box10541_4_gram25_run0 :=
  box10541_4_gram25_run0_eq

def box10541_4_gram25 : Tree 12 := .close 8 0x90626032927197616341726061406043
private theorem box10541_4_gram25_checked : box10541_4_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram25_run (by decide +kernel)

def box10541_4_gram23 : Tree 12 := .split 11 0x43108143a04390414031431086736173603240314310 4 6 (-158702531986861) box10541_4_gram24 box10541_4_gram25
private theorem box10541_4_gram23_checked : box10541_4_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram23_run box10541_4_gram23_left_eq box10541_4_gram23_right_eq box10541_4_gram24_checked box10541_4_gram25_checked

private def box10541_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram22_right.bind (run row10541Orientation.signs 9 0x607370838143a04380439041431040314310))).map Grid.toRows)
private def box10541_4_gram26_run0 : Option (Grid 12) := box10541_4_gram26_run0Rows.map Grid.ofRows
private theorem box10541_4_gram26_run0_eq : (box10541_4_gram22_right.bind (run row10541Orientation.signs 9 0x607370838143a04380439041431040314310)) = box10541_4_gram26_run0 := by decide +kernel

private theorem box10541_4_gram26_run : box10541_4_gram22_right.bind (run row10541Orientation.signs 9 0x607370838143a04380439041431040314310) = box10541_4_gram26_run0 :=
  box10541_4_gram26_run0_eq

private def box10541_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram26_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram26_left : Option (Grid 12) := box10541_4_gram26_leftRows.map Grid.ofRows
private theorem box10541_4_gram26_left_eq : splitChild? row10541Orientation.signs box10541_4_gram26_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram26_left := by decide +kernel

private def box10541_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram26_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram26_right : Option (Grid 12) := box10541_4_gram26_rightRows.map Grid.ofRows
private theorem box10541_4_gram26_right_eq : splitChild? row10541Orientation.signs box10541_4_gram26_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram26_right := by decide +kernel

private def box10541_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram26_left.bind (run row10541Orientation.signs 7 0x74308694938498a4a9647496a694))).map Grid.toRows)
private def box10541_4_gram27_run0 : Option (Grid 12) := box10541_4_gram27_run0Rows.map Grid.ofRows
private theorem box10541_4_gram27_run0_eq : (box10541_4_gram26_left.bind (run row10541Orientation.signs 7 0x74308694938498a4a9647496a694)) = box10541_4_gram27_run0 := by decide +kernel

private theorem box10541_4_gram27_run : box10541_4_gram26_left.bind (run row10541Orientation.signs 7 0x74308694938498a4a9647496a694) = box10541_4_gram27_run0 :=
  box10541_4_gram27_run0_eq

private def box10541_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram27_run0 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box10541_4_gram27_left : Option (Grid 12) := box10541_4_gram27_leftRows.map Grid.ofRows
private theorem box10541_4_gram27_left_eq : splitChild? row10541Orientation.signs box10541_4_gram27_run0 0 0 3 6 (88303735957384) false = box10541_4_gram27_left := by decide +kernel

private def box10541_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram27_run0 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box10541_4_gram27_right : Option (Grid 12) := box10541_4_gram27_rightRows.map Grid.ofRows
private theorem box10541_4_gram27_right_eq : splitChild? row10541Orientation.signs box10541_4_gram27_run0 0 0 3 6 (88303735957384) true = box10541_4_gram27_right := by decide +kernel

private def box10541_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram27_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_4_gram28_run0 : Option (Grid 12) := box10541_4_gram28_run0Rows.map Grid.ofRows
private theorem box10541_4_gram28_run0_eq : (box10541_4_gram27_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_4_gram28_run0 := by decide +kernel

private theorem box10541_4_gram28_run : box10541_4_gram27_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_4_gram28_run0 :=
  box10541_4_gram28_run0_eq

private def box10541_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram28_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box10541_4_gram28_left : Option (Grid 12) := box10541_4_gram28_leftRows.map Grid.ofRows
private theorem box10541_4_gram28_left_eq : splitChild? row10541Orientation.signs box10541_4_gram28_run0 0 0 4 6 (-182168797330019) false = box10541_4_gram28_left := by decide +kernel

private def box10541_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram28_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box10541_4_gram28_right : Option (Grid 12) := box10541_4_gram28_rightRows.map Grid.ofRows
private theorem box10541_4_gram28_right_eq : splitChild? row10541Orientation.signs box10541_4_gram28_run0 0 0 4 6 (-182168797330019) true = box10541_4_gram28_right := by decide +kernel

private def box10541_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram28_left.bind (run row10541Orientation.signs 16 0x9084906298719271976160a861a4a6948694a194a094a96497646183a6436143))).map Grid.toRows)
private def box10541_4_gram29_run0 : Option (Grid 12) := box10541_4_gram29_run0Rows.map Grid.ofRows
private theorem box10541_4_gram29_run0_eq : (box10541_4_gram28_left.bind (run row10541Orientation.signs 16 0x9084906298719271976160a861a4a6948694a194a094a96497646183a6436143)) = box10541_4_gram29_run0 := by decide +kernel

private theorem box10541_4_gram29_run : box10541_4_gram28_left.bind (run row10541Orientation.signs 16 0x9084906298719271976160a861a4a6948694a194a094a96497646183a6436143) = box10541_4_gram29_run0 :=
  box10541_4_gram29_run0_eq

def box10541_4_gram29 : Tree 12 := .close 16 0x9084906298719271976160a861a4a6948694a194a094a96497646183a6436143
private theorem box10541_4_gram29_checked : box10541_4_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram29_run (by decide +kernel)

private def box10541_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_4_gram30_run0 : Option (Grid 12) := box10541_4_gram30_run0Rows.map Grid.ofRows
private theorem box10541_4_gram30_run0_eq : (box10541_4_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_4_gram30_run0 := by decide +kernel

private theorem box10541_4_gram30_run : box10541_4_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_4_gram30_run0 :=
  box10541_4_gram30_run0_eq

def box10541_4_gram30 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_4_gram30_checked : box10541_4_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram30_run (by decide +kernel)

def box10541_4_gram28 : Tree 12 := .split 2 0x86737263 4 6 (-182168797330019) box10541_4_gram29 box10541_4_gram30
private theorem box10541_4_gram28_checked : box10541_4_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram28_run box10541_4_gram28_left_eq box10541_4_gram28_right_eq box10541_4_gram29_checked box10541_4_gram30_checked

private def box10541_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram27_right.bind (run row10541Orientation.signs 2 0x60737263))).map Grid.toRows)
private def box10541_4_gram31_run0 : Option (Grid 12) := box10541_4_gram31_run0Rows.map Grid.ofRows
private theorem box10541_4_gram31_run0_eq : (box10541_4_gram27_right.bind (run row10541Orientation.signs 2 0x60737263)) = box10541_4_gram31_run0 := by decide +kernel

private theorem box10541_4_gram31_run : box10541_4_gram27_right.bind (run row10541Orientation.signs 2 0x60737263) = box10541_4_gram31_run0 :=
  box10541_4_gram31_run0_eq

private def box10541_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram31_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box10541_4_gram31_left : Option (Grid 12) := box10541_4_gram31_leftRows.map Grid.ofRows
private theorem box10541_4_gram31_left_eq : splitChild? row10541Orientation.signs box10541_4_gram31_run0 0 0 4 6 (-182168797330019) false = box10541_4_gram31_left := by decide +kernel

private def box10541_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram31_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box10541_4_gram31_right : Option (Grid 12) := box10541_4_gram31_rightRows.map Grid.ofRows
private theorem box10541_4_gram31_right_eq : splitChild? row10541Orientation.signs box10541_4_gram31_run0 0 0 4 6 (-182168797330019) true = box10541_4_gram31_right := by decide +kernel

private def box10541_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643))).map Grid.toRows)
private def box10541_4_gram32_run0 : Option (Grid 12) := box10541_4_gram32_run0Rows.map Grid.ofRows
private theorem box10541_4_gram32_run0_eq : (box10541_4_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643)) = box10541_4_gram32_run0 := by decide +kernel

private theorem box10541_4_gram32_run : box10541_4_gram31_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a1946194a9649764a643) = box10541_4_gram32_run0 :=
  box10541_4_gram32_run0_eq

def box10541_4_gram32 : Tree 12 := .close 11 0x9084906298719271976161a4a1946194a9649764a643
private theorem box10541_4_gram32_checked : box10541_4_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram32_run (by decide +kernel)

private def box10541_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061306043))).map Grid.toRows)
private def box10541_4_gram33_run0 : Option (Grid 12) := box10541_4_gram33_run0Rows.map Grid.ofRows
private theorem box10541_4_gram33_run0_eq : (box10541_4_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061306043)) = box10541_4_gram33_run0 := by decide +kernel

private theorem box10541_4_gram33_run : box10541_4_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061306043) = box10541_4_gram33_run0 :=
  box10541_4_gram33_run0_eq

def box10541_4_gram33 : Tree 12 := .close 8 0x90439362906292719761326061306043
private theorem box10541_4_gram33_checked : box10541_4_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram33_run (by decide +kernel)

def box10541_4_gram31 : Tree 12 := .split 2 0x60737263 4 6 (-182168797330019) box10541_4_gram32 box10541_4_gram33
private theorem box10541_4_gram31_checked : box10541_4_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram31_run box10541_4_gram31_left_eq box10541_4_gram31_right_eq box10541_4_gram32_checked box10541_4_gram33_checked

def box10541_4_gram27 : Tree 12 := .split 7 0x74308694938498a4a9647496a694 3 6 (88303735957384) box10541_4_gram28 box10541_4_gram31
private theorem box10541_4_gram27_checked : box10541_4_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram27_run box10541_4_gram27_left_eq box10541_4_gram27_right_eq box10541_4_gram28_checked box10541_4_gram31_checked

private def box10541_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram26_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614061306043))).map Grid.toRows)
private def box10541_4_gram34_run0 : Option (Grid 12) := box10541_4_gram34_run0Rows.map Grid.ofRows
private theorem box10541_4_gram34_run0_eq : (box10541_4_gram26_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614061306043)) = box10541_4_gram34_run0 := by decide +kernel

private theorem box10541_4_gram34_run : box10541_4_gram26_right.bind (run row10541Orientation.signs 8 0x90849062987192719761614061306043) = box10541_4_gram34_run0 :=
  box10541_4_gram34_run0_eq

def box10541_4_gram34 : Tree 12 := .close 8 0x90849062987192719761614061306043
private theorem box10541_4_gram34_checked : box10541_4_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram34_run (by decide +kernel)

def box10541_4_gram26 : Tree 12 := .split 9 0x607370838143a04380439041431040314310 4 6 (-158702531986861) box10541_4_gram27 box10541_4_gram34
private theorem box10541_4_gram26_checked : box10541_4_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram26_run box10541_4_gram26_left_eq box10541_4_gram26_right_eq box10541_4_gram27_checked box10541_4_gram34_checked

def box10541_4_gram22 : Tree 12 := .split 7 0x4031431040314310403143104031 3 6 (64837470614226) box10541_4_gram23 box10541_4_gram26
private theorem box10541_4_gram22_checked : box10541_4_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram22_run box10541_4_gram22_left_eq box10541_4_gram22_right_eq box10541_4_gram23_checked box10541_4_gram26_checked

def box10541_4_gram2 : Tree 12 := .split 0 0x0 3 4 (91021475471103) box10541_4_gram3 box10541_4_gram22
private theorem box10541_4_gram2_checked : box10541_4_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram2_run box10541_4_gram2_left_eq box10541_4_gram2_right_eq box10541_4_gram3_checked box10541_4_gram22_checked

private def box10541_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram1_right.bind (run row10541Orientation.signs 2 0x86944310))).map Grid.toRows)
private def box10541_4_gram35_run0 : Option (Grid 12) := box10541_4_gram35_run0Rows.map Grid.ofRows
private theorem box10541_4_gram35_run0_eq : (box10541_4_gram1_right.bind (run row10541Orientation.signs 2 0x86944310)) = box10541_4_gram35_run0 := by decide +kernel

private theorem box10541_4_gram35_run : box10541_4_gram1_right.bind (run row10541Orientation.signs 2 0x86944310) = box10541_4_gram35_run0 :=
  box10541_4_gram35_run0_eq

private def box10541_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram35_run0 0 0 3 4 (91021475471103) false).map Grid.toRows)
private def box10541_4_gram35_left : Option (Grid 12) := box10541_4_gram35_leftRows.map Grid.ofRows
private theorem box10541_4_gram35_left_eq : splitChild? row10541Orientation.signs box10541_4_gram35_run0 0 0 3 4 (91021475471103) false = box10541_4_gram35_left := by decide +kernel

private def box10541_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram35_run0 0 0 3 4 (91021475471103) true).map Grid.toRows)
private def box10541_4_gram35_right : Option (Grid 12) := box10541_4_gram35_rightRows.map Grid.ofRows
private theorem box10541_4_gram35_right_eq : splitChild? row10541Orientation.signs box10541_4_gram35_run0 0 0 3 4 (91021475471103) true = box10541_4_gram35_right := by decide +kernel

private def box10541_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram35_left.bind (run row10541Orientation.signs 8 0x61736043634040314380814360434031))).map Grid.toRows)
private def box10541_4_gram36_run0 : Option (Grid 12) := box10541_4_gram36_run0Rows.map Grid.ofRows
private theorem box10541_4_gram36_run0_eq : (box10541_4_gram35_left.bind (run row10541Orientation.signs 8 0x61736043634040314380814360434031)) = box10541_4_gram36_run0 := by decide +kernel

private theorem box10541_4_gram36_run : box10541_4_gram35_left.bind (run row10541Orientation.signs 8 0x61736043634040314380814360434031) = box10541_4_gram36_run0 :=
  box10541_4_gram36_run0_eq

private def box10541_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram36_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box10541_4_gram36_left : Option (Grid 12) := box10541_4_gram36_leftRows.map Grid.ofRows
private theorem box10541_4_gram36_left_eq : splitChild? row10541Orientation.signs box10541_4_gram36_run0 0 0 4 6 (-64837470614227) false = box10541_4_gram36_left := by decide +kernel

private def box10541_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram36_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box10541_4_gram36_right : Option (Grid 12) := box10541_4_gram36_rightRows.map Grid.ofRows
private theorem box10541_4_gram36_right_eq : splitChild? row10541Orientation.signs box10541_4_gram36_run0 0 0 4 6 (-64837470614227) true = box10541_4_gram36_right := by decide +kernel

private def box10541_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140))).map Grid.toRows)
private def box10541_4_gram37_run0 : Option (Grid 12) := box10541_4_gram37_run0Rows.map Grid.ofRows
private theorem box10541_4_gram37_run0_eq : (box10541_4_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140)) = box10541_4_gram37_run0 := by decide +kernel

private theorem box10541_4_gram37_run : box10541_4_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140) = box10541_4_gram37_run0 :=
  box10541_4_gram37_run0_eq

def box10541_4_gram37 : Tree 12 := .close 8 0x86949871976186418631618486736140
private theorem box10541_4_gram37_checked : box10541_4_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram37_run (by decide +kernel)

private def box10541_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram36_right.bind (run row10541Orientation.signs 7 0x4083406360324361326063406140))).map Grid.toRows)
private def box10541_4_gram38_run0 : Option (Grid 12) := box10541_4_gram38_run0Rows.map Grid.ofRows
private theorem box10541_4_gram38_run0_eq : (box10541_4_gram36_right.bind (run row10541Orientation.signs 7 0x4083406360324361326063406140)) = box10541_4_gram38_run0 := by decide +kernel

private theorem box10541_4_gram38_run : box10541_4_gram36_right.bind (run row10541Orientation.signs 7 0x4083406360324361326063406140) = box10541_4_gram38_run0 :=
  box10541_4_gram38_run0_eq

def box10541_4_gram38 : Tree 12 := .close 7 0x4083406360324361326063406140
private theorem box10541_4_gram38_checked : box10541_4_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram38_run (by decide +kernel)

def box10541_4_gram36 : Tree 12 := .split 8 0x61736043634040314380814360434031 4 6 (-64837470614227) box10541_4_gram37 box10541_4_gram38
private theorem box10541_4_gram36_checked : box10541_4_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram35_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram36_run box10541_4_gram36_left_eq box10541_4_gram36_right_eq box10541_4_gram37_checked box10541_4_gram38_checked

private def box10541_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram35_right.bind (run row10541Orientation.signs 14 0x40636043603240316340324043104210427660434031743043104031))).map Grid.toRows)
private def box10541_4_gram39_run0 : Option (Grid 12) := box10541_4_gram39_run0Rows.map Grid.ofRows
private theorem box10541_4_gram39_run0_eq : (box10541_4_gram35_right.bind (run row10541Orientation.signs 14 0x40636043603240316340324043104210427660434031743043104031)) = box10541_4_gram39_run0 := by decide +kernel

private theorem box10541_4_gram39_run : box10541_4_gram35_right.bind (run row10541Orientation.signs 14 0x40636043603240316340324043104210427660434031743043104031) = box10541_4_gram39_run0 :=
  box10541_4_gram39_run0_eq

def box10541_4_gram39 : Tree 12 := .close 14 0x40636043603240316340324043104210427660434031743043104031
private theorem box10541_4_gram39_checked : box10541_4_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram39_run (by decide +kernel)

def box10541_4_gram35 : Tree 12 := .split 2 0x86944310 3 4 (91021475471103) box10541_4_gram36 box10541_4_gram39
private theorem box10541_4_gram35_checked : box10541_4_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram35_run box10541_4_gram35_left_eq box10541_4_gram35_right_eq box10541_4_gram36_checked box10541_4_gram39_checked

def box10541_4_gram1 : Tree 12 := .split 11 0x40314380431040314310438040314380431040314380 4 6 (-111770001300544) box10541_4_gram2 box10541_4_gram35
private theorem box10541_4_gram1_checked : box10541_4_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram1_run box10541_4_gram1_left_eq box10541_4_gram1_right_eq box10541_4_gram2_checked box10541_4_gram35_checked

private def box10541_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram0_right.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310607340314380))).map Grid.toRows)
private def box10541_4_gram40_run0 : Option (Grid 12) := box10541_4_gram40_run0Rows.map Grid.ofRows
private theorem box10541_4_gram40_run0_eq : (box10541_4_gram0_right.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310607340314380)) = box10541_4_gram40_run0 := by decide +kernel

private theorem box10541_4_gram40_run : box10541_4_gram0_right.bind (run row10541Orientation.signs 12 0x403143804310403143804310403143804310607340314380) = box10541_4_gram40_run0 :=
  box10541_4_gram40_run0_eq

private def box10541_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram40_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box10541_4_gram40_left : Option (Grid 12) := box10541_4_gram40_leftRows.map Grid.ofRows
private theorem box10541_4_gram40_left_eq : splitChild? row10541Orientation.signs box10541_4_gram40_run0 0 0 4 6 (-111770001300544) false = box10541_4_gram40_left := by decide +kernel

private def box10541_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram40_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box10541_4_gram40_right : Option (Grid 12) := box10541_4_gram40_rightRows.map Grid.ofRows
private theorem box10541_4_gram40_right_eq : splitChild? row10541Orientation.signs box10541_4_gram40_run0 0 0 4 6 (-111770001300544) true = box10541_4_gram40_right := by decide +kernel

private theorem box10541_4_gram41_run : box10541_4_gram40_left.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram40_left :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram40_left

private def box10541_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram40_left 0 0 3 4 (91021475471103) false).map Grid.toRows)
private def box10541_4_gram41_left : Option (Grid 12) := box10541_4_gram41_leftRows.map Grid.ofRows
private theorem box10541_4_gram41_left_eq : splitChild? row10541Orientation.signs box10541_4_gram40_left 0 0 3 4 (91021475471103) false = box10541_4_gram41_left := by decide +kernel

private def box10541_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram40_left 0 0 3 4 (91021475471103) true).map Grid.toRows)
private def box10541_4_gram41_right : Option (Grid 12) := box10541_4_gram41_rightRows.map Grid.ofRows
private theorem box10541_4_gram41_right_eq : splitChild? row10541Orientation.signs box10541_4_gram40_left 0 0 3 4 (91021475471103) true = box10541_4_gram41_right := by decide +kernel

private def box10541_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram41_left.bind (run row10541Orientation.signs 23 0x40314380803140314380814380314031438081438031403143808143803140314380814340314380934190414031))).map Grid.toRows)
private def box10541_4_gram42_run0 : Option (Grid 12) := box10541_4_gram42_run0Rows.map Grid.ofRows
private theorem box10541_4_gram42_run0_eq : (box10541_4_gram41_left.bind (run row10541Orientation.signs 23 0x40314380803140314380814380314031438081438031403143808143803140314380814340314380934190414031)) = box10541_4_gram42_run0 := by decide +kernel

private theorem box10541_4_gram42_run : box10541_4_gram41_left.bind (run row10541Orientation.signs 23 0x40314380803140314380814380314031438081438031403143808143803140314380814340314380934190414031) = box10541_4_gram42_run0 :=
  box10541_4_gram42_run0_eq

private def box10541_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram42_run0 0 0 3 6 (158702531986860) false).map Grid.toRows)
private def box10541_4_gram42_left : Option (Grid 12) := box10541_4_gram42_leftRows.map Grid.ofRows
private theorem box10541_4_gram42_left_eq : splitChild? row10541Orientation.signs box10541_4_gram42_run0 0 0 3 6 (158702531986860) false = box10541_4_gram42_left := by decide +kernel

private def box10541_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram42_run0 0 0 3 6 (158702531986860) true).map Grid.toRows)
private def box10541_4_gram42_right : Option (Grid 12) := box10541_4_gram42_rightRows.map Grid.ofRows
private theorem box10541_4_gram42_right_eq : splitChild? row10541Orientation.signs box10541_4_gram42_run0 0 0 3 6 (158702531986860) true = box10541_4_gram42_right := by decide +kernel

private def box10541_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram42_left.bind (run row10541Orientation.signs 2 0x74307063))).map Grid.toRows)
private def box10541_4_gram43_run0 : Option (Grid 12) := box10541_4_gram43_run0Rows.map Grid.ofRows
private theorem box10541_4_gram43_run0_eq : (box10541_4_gram42_left.bind (run row10541Orientation.signs 2 0x74307063)) = box10541_4_gram43_run0 := by decide +kernel

private theorem box10541_4_gram43_run : box10541_4_gram42_left.bind (run row10541Orientation.signs 2 0x74307063) = box10541_4_gram43_run0 :=
  box10541_4_gram43_run0_eq

private def box10541_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram43_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram43_left : Option (Grid 12) := box10541_4_gram43_leftRows.map Grid.ofRows
private theorem box10541_4_gram43_left_eq : splitChild? row10541Orientation.signs box10541_4_gram43_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram43_left := by decide +kernel

private def box10541_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram43_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram43_right : Option (Grid 12) := box10541_4_gram43_rightRows.map Grid.ofRows
private theorem box10541_4_gram43_right_eq : splitChild? row10541Orientation.signs box10541_4_gram43_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram43_right := by decide +kernel

private def box10541_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram43_left.bind (run row10541Orientation.signs 2 0xa964a694))).map Grid.toRows)
private def box10541_4_gram44_run0 : Option (Grid 12) := box10541_4_gram44_run0Rows.map Grid.ofRows
private theorem box10541_4_gram44_run0_eq : (box10541_4_gram43_left.bind (run row10541Orientation.signs 2 0xa964a694)) = box10541_4_gram44_run0 := by decide +kernel

private theorem box10541_4_gram44_run : box10541_4_gram43_left.bind (run row10541Orientation.signs 2 0xa964a694) = box10541_4_gram44_run0 :=
  box10541_4_gram44_run0_eq

private def box10541_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram44_run0 0 0 3 6 (135236266643701) false).map Grid.toRows)
private def box10541_4_gram44_left : Option (Grid 12) := box10541_4_gram44_leftRows.map Grid.ofRows
private theorem box10541_4_gram44_left_eq : splitChild? row10541Orientation.signs box10541_4_gram44_run0 0 0 3 6 (135236266643701) false = box10541_4_gram44_left := by decide +kernel

private def box10541_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram44_run0 0 0 3 6 (135236266643701) true).map Grid.toRows)
private def box10541_4_gram44_right : Option (Grid 12) := box10541_4_gram44_rightRows.map Grid.ofRows
private theorem box10541_4_gram44_right_eq : splitChild? row10541Orientation.signs box10541_4_gram44_run0 0 0 3 6 (135236266643701) true = box10541_4_gram44_right := by decide +kernel

private def box10541_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram44_left.bind (run row10541Orientation.signs 26 0x3190913093109084936290626032927198a032402130429672639062927132402130726342633240429692712170a07372637063))).map Grid.toRows)
private def box10541_4_gram45_run0 : Option (Grid 12) := box10541_4_gram45_run0Rows.map Grid.ofRows
private theorem box10541_4_gram45_run0_eq : (box10541_4_gram44_left.bind (run row10541Orientation.signs 26 0x3190913093109084936290626032927198a032402130429672639062927132402130726342633240429692712170a07372637063)) = box10541_4_gram45_run0 := by decide +kernel

private theorem box10541_4_gram45_run : box10541_4_gram44_left.bind (run row10541Orientation.signs 26 0x3190913093109084936290626032927198a032402130429672639062927132402130726342633240429692712170a07372637063) = box10541_4_gram45_run0 :=
  box10541_4_gram45_run0_eq

def box10541_4_gram45 : Tree 12 := .close 26 0x3190913093109084936290626032927198a032402130429672639062927132402130726342633240429692712170a07372637063
private theorem box10541_4_gram45_checked : box10541_4_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram45_run (by decide +kernel)

private def box10541_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram44_right.bind (run row10541Orientation.signs 22 0x721021967096908461329271972198a02170324072634263324042969062927121706130a073607372637063))).map Grid.toRows)
private def box10541_4_gram46_run0 : Option (Grid 12) := box10541_4_gram46_run0Rows.map Grid.ofRows
private theorem box10541_4_gram46_run0_eq : (box10541_4_gram44_right.bind (run row10541Orientation.signs 22 0x721021967096908461329271972198a02170324072634263324042969062927121706130a073607372637063)) = box10541_4_gram46_run0 := by decide +kernel

private theorem box10541_4_gram46_run : box10541_4_gram44_right.bind (run row10541Orientation.signs 22 0x721021967096908461329271972198a02170324072634263324042969062927121706130a073607372637063) = box10541_4_gram46_run0 :=
  box10541_4_gram46_run0_eq

def box10541_4_gram46 : Tree 12 := .close 22 0x721021967096908461329271972198a02170324072634263324042969062927121706130a073607372637063
private theorem box10541_4_gram46_checked : box10541_4_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram46_run (by decide +kernel)

def box10541_4_gram44 : Tree 12 := .split 2 0xa964a694 3 6 (135236266643701) box10541_4_gram45 box10541_4_gram46
private theorem box10541_4_gram44_checked : box10541_4_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram44_run box10541_4_gram44_left_eq box10541_4_gram44_right_eq box10541_4_gram45_checked box10541_4_gram46_checked

private def box10541_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram43_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_4_gram47_run0 : Option (Grid 12) := box10541_4_gram47_run0Rows.map Grid.ofRows
private theorem box10541_4_gram47_run0_eq : (box10541_4_gram43_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_4_gram47_run0 := by decide +kernel

private theorem box10541_4_gram47_run : box10541_4_gram43_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_4_gram47_run0 :=
  box10541_4_gram47_run0_eq

private def box10541_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram47_run0 0 0 3 6 (135236266643701) false).map Grid.toRows)
private def box10541_4_gram47_left : Option (Grid 12) := box10541_4_gram47_leftRows.map Grid.ofRows
private theorem box10541_4_gram47_left_eq : splitChild? row10541Orientation.signs box10541_4_gram47_run0 0 0 3 6 (135236266643701) false = box10541_4_gram47_left := by decide +kernel

private def box10541_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram47_run0 0 0 3 6 (135236266643701) true).map Grid.toRows)
private def box10541_4_gram47_right : Option (Grid 12) := box10541_4_gram47_rightRows.map Grid.ofRows
private theorem box10541_4_gram47_right_eq : splitChild? row10541Orientation.signs box10541_4_gram47_run0 0 0 3 6 (135236266643701) true = box10541_4_gram47_right := by decide +kernel

private def box10541_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram47_left.bind (run row10541Orientation.signs 18 0x908490629871927197619764746374204210429672639271217032606130726370636043))).map Grid.toRows)
private def box10541_4_gram48_run0 : Option (Grid 12) := box10541_4_gram48_run0Rows.map Grid.ofRows
private theorem box10541_4_gram48_run0_eq : (box10541_4_gram47_left.bind (run row10541Orientation.signs 18 0x908490629871927197619764746374204210429672639271217032606130726370636043)) = box10541_4_gram48_run0 := by decide +kernel

private theorem box10541_4_gram48_run : box10541_4_gram47_left.bind (run row10541Orientation.signs 18 0x908490629871927197619764746374204210429672639271217032606130726370636043) = box10541_4_gram48_run0 :=
  box10541_4_gram48_run0_eq

def box10541_4_gram48 : Tree 12 := .close 18 0x908490629871927197619764746374204210429672639271217032606130726370636043
private theorem box10541_4_gram48_checked : box10541_4_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram48_run (by decide +kernel)

private def box10541_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram47_right.bind (run row10541Orientation.signs 24 0x706272917091907197619721217061309764726390626132603292713240742042104296976492712170743072637063))).map Grid.toRows)
private def box10541_4_gram49_run0 : Option (Grid 12) := box10541_4_gram49_run0Rows.map Grid.ofRows
private theorem box10541_4_gram49_run0_eq : (box10541_4_gram47_right.bind (run row10541Orientation.signs 24 0x706272917091907197619721217061309764726390626132603292713240742042104296976492712170743072637063)) = box10541_4_gram49_run0 := by decide +kernel

private theorem box10541_4_gram49_run : box10541_4_gram47_right.bind (run row10541Orientation.signs 24 0x706272917091907197619721217061309764726390626132603292713240742042104296976492712170743072637063) = box10541_4_gram49_run0 :=
  box10541_4_gram49_run0_eq

def box10541_4_gram49 : Tree 12 := .close 24 0x706272917091907197619721217061309764726390626132603292713240742042104296976492712170743072637063
private theorem box10541_4_gram49_checked : box10541_4_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram49_run (by decide +kernel)

def box10541_4_gram47 : Tree 12 := .split 1 0x9764 3 6 (135236266643701) box10541_4_gram48 box10541_4_gram49
private theorem box10541_4_gram47_checked : box10541_4_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram47_run box10541_4_gram47_left_eq box10541_4_gram47_right_eq box10541_4_gram48_checked box10541_4_gram49_checked

def box10541_4_gram43 : Tree 12 := .split 2 0x74307063 4 6 (-158702531986861) box10541_4_gram44 box10541_4_gram47
private theorem box10541_4_gram43_checked : box10541_4_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram43_run box10541_4_gram43_left_eq box10541_4_gram43_right_eq box10541_4_gram44_checked box10541_4_gram47_checked

private def box10541_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram42_right.bind (run row10541Orientation.signs 3 0x321021303276))).map Grid.toRows)
private def box10541_4_gram50_run0 : Option (Grid 12) := box10541_4_gram50_run0Rows.map Grid.ofRows
private theorem box10541_4_gram50_run0_eq : (box10541_4_gram42_right.bind (run row10541Orientation.signs 3 0x321021303276)) = box10541_4_gram50_run0 := by decide +kernel

private theorem box10541_4_gram50_run : box10541_4_gram42_right.bind (run row10541Orientation.signs 3 0x321021303276) = box10541_4_gram50_run0 :=
  box10541_4_gram50_run0_eq

private def box10541_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram50_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram50_left : Option (Grid 12) := box10541_4_gram50_leftRows.map Grid.ofRows
private theorem box10541_4_gram50_left_eq : splitChild? row10541Orientation.signs box10541_4_gram50_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram50_left := by decide +kernel

private def box10541_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram50_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram50_right : Option (Grid 12) := box10541_4_gram50_rightRows.map Grid.ofRows
private theorem box10541_4_gram50_right_eq : splitChild? row10541Orientation.signs box10541_4_gram50_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram50_right := by decide +kernel

private def box10541_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram50_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_4_gram51_run0 : Option (Grid 12) := box10541_4_gram51_run0Rows.map Grid.ofRows
private theorem box10541_4_gram51_run0_eq : (box10541_4_gram50_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_4_gram51_run0 := by decide +kernel

private theorem box10541_4_gram51_run : box10541_4_gram50_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_4_gram51_run0 :=
  box10541_4_gram51_run0_eq

private def box10541_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram51_run0 0 0 3 6 (182168797330018) false).map Grid.toRows)
private def box10541_4_gram51_left : Option (Grid 12) := box10541_4_gram51_leftRows.map Grid.ofRows
private theorem box10541_4_gram51_left_eq : splitChild? row10541Orientation.signs box10541_4_gram51_run0 0 0 3 6 (182168797330018) false = box10541_4_gram51_left := by decide +kernel

private def box10541_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram51_run0 0 0 3 6 (182168797330018) true).map Grid.toRows)
private def box10541_4_gram51_right : Option (Grid 12) := box10541_4_gram51_rightRows.map Grid.ofRows
private theorem box10541_4_gram51_right_eq : splitChild? row10541Orientation.signs box10541_4_gram51_run0 0 0 3 6 (182168797330018) true = box10541_4_gram51_right := by decide +kernel

private def box10541_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram51_left.bind (run row10541Orientation.signs 6 0x749697212170743072637063))).map Grid.toRows)
private def box10541_4_gram52_run0 : Option (Grid 12) := box10541_4_gram52_run0Rows.map Grid.ofRows
private theorem box10541_4_gram52_run0_eq : (box10541_4_gram51_left.bind (run row10541Orientation.signs 6 0x749697212170743072637063)) = box10541_4_gram52_run0 := by decide +kernel

private theorem box10541_4_gram52_run : box10541_4_gram51_left.bind (run row10541Orientation.signs 6 0x749697212170743072637063) = box10541_4_gram52_run0 :=
  box10541_4_gram52_run0_eq

def box10541_4_gram52 : Tree 12 := .close 6 0x749697212170743072637063
private theorem box10541_4_gram52_checked : box10541_4_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram52_run (by decide +kernel)

private def box10541_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram51_right.bind (run row10541Orientation.signs 8 0x97619721726061302130327660737063))).map Grid.toRows)
private def box10541_4_gram53_run0 : Option (Grid 12) := box10541_4_gram53_run0Rows.map Grid.ofRows
private theorem box10541_4_gram53_run0_eq : (box10541_4_gram51_right.bind (run row10541Orientation.signs 8 0x97619721726061302130327660737063)) = box10541_4_gram53_run0 := by decide +kernel

private theorem box10541_4_gram53_run : box10541_4_gram51_right.bind (run row10541Orientation.signs 8 0x97619721726061302130327660737063) = box10541_4_gram53_run0 :=
  box10541_4_gram53_run0_eq

def box10541_4_gram53 : Tree 12 := .close 8 0x97619721726061302130327660737063
private theorem box10541_4_gram53_checked : box10541_4_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram53_run (by decide +kernel)

def box10541_4_gram51 : Tree 12 := .split 1 0x6194 3 6 (182168797330018) box10541_4_gram52 box10541_4_gram53
private theorem box10541_4_gram51_checked : box10541_4_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram51_run box10541_4_gram51_left_eq box10541_4_gram51_right_eq box10541_4_gram52_checked box10541_4_gram53_checked

private theorem box10541_4_gram54_run : box10541_4_gram50_right.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram50_right :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram50_right

private def box10541_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram50_right 0 0 3 6 (182168797330018) false).map Grid.toRows)
private def box10541_4_gram54_left : Option (Grid 12) := box10541_4_gram54_leftRows.map Grid.ofRows
private theorem box10541_4_gram54_left_eq : splitChild? row10541Orientation.signs box10541_4_gram50_right 0 0 3 6 (182168797330018) false = box10541_4_gram54_left := by decide +kernel

private def box10541_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram50_right 0 0 3 6 (182168797330018) true).map Grid.toRows)
private def box10541_4_gram54_right : Option (Grid 12) := box10541_4_gram54_rightRows.map Grid.ofRows
private theorem box10541_4_gram54_right_eq : splitChild? row10541Orientation.signs box10541_4_gram50_right 0 0 3 6 (182168797330018) true = box10541_4_gram54_right := by decide +kernel

private def box10541_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram54_left.bind (run row10541Orientation.signs 13 0x9310937691769062927190719041972121706130607372637063))).map Grid.toRows)
private def box10541_4_gram55_run0 : Option (Grid 12) := box10541_4_gram55_run0Rows.map Grid.ofRows
private theorem box10541_4_gram55_run0_eq : (box10541_4_gram54_left.bind (run row10541Orientation.signs 13 0x9310937691769062927190719041972121706130607372637063)) = box10541_4_gram55_run0 := by decide +kernel

private theorem box10541_4_gram55_run : box10541_4_gram54_left.bind (run row10541Orientation.signs 13 0x9310937691769062927190719041972121706130607372637063) = box10541_4_gram55_run0 :=
  box10541_4_gram55_run0_eq

def box10541_4_gram55 : Tree 12 := .close 13 0x9310937691769062927190719041972121706130607372637063
private theorem box10541_4_gram55_checked : box10541_4_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram55_run (by decide +kernel)

private def box10541_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram54_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063))).map Grid.toRows)
private def box10541_4_gram56_run0 : Option (Grid 12) := box10541_4_gram56_run0Rows.map Grid.ofRows
private theorem box10541_4_gram56_run0_eq : (box10541_4_gram54_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063)) = box10541_4_gram56_run0 := by decide +kernel

private theorem box10541_4_gram56_run : box10541_4_gram54_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063) = box10541_4_gram56_run0 :=
  box10541_4_gram56_run0_eq

def box10541_4_gram56 : Tree 12 := .close 9 0x769197619721726061302130327660737063
private theorem box10541_4_gram56_checked : box10541_4_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram56_run (by decide +kernel)

def box10541_4_gram54 : Tree 12 := .split 0 0x0 3 6 (182168797330018) box10541_4_gram55 box10541_4_gram56
private theorem box10541_4_gram54_checked : box10541_4_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram54_run box10541_4_gram54_left_eq box10541_4_gram54_right_eq box10541_4_gram55_checked box10541_4_gram56_checked

def box10541_4_gram50 : Tree 12 := .split 3 0x321021303276 4 6 (-158702531986861) box10541_4_gram51 box10541_4_gram54
private theorem box10541_4_gram50_checked : box10541_4_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram50_run box10541_4_gram50_left_eq box10541_4_gram50_right_eq box10541_4_gram51_checked box10541_4_gram54_checked

def box10541_4_gram42 : Tree 12 := .split 23 0x40314380803140314380814380314031438081438031403143808143803140314380814340314380934190414031 3 6 (158702531986860) box10541_4_gram43 box10541_4_gram50
private theorem box10541_4_gram42_checked : box10541_4_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram42_run box10541_4_gram42_left_eq box10541_4_gram42_right_eq box10541_4_gram43_checked box10541_4_gram50_checked

private def box10541_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram41_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031))).map Grid.toRows)
private def box10541_4_gram57_run0 : Option (Grid 12) := box10541_4_gram57_run0Rows.map Grid.ofRows
private theorem box10541_4_gram57_run0_eq : (box10541_4_gram41_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031)) = box10541_4_gram57_run0 := by decide +kernel

private theorem box10541_4_gram57_run : box10541_4_gram41_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031) = box10541_4_gram57_run0 :=
  box10541_4_gram57_run0_eq

private def box10541_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram57_run0 0 0 3 6 (158702531986860) false).map Grid.toRows)
private def box10541_4_gram57_left : Option (Grid 12) := box10541_4_gram57_leftRows.map Grid.ofRows
private theorem box10541_4_gram57_left_eq : splitChild? row10541Orientation.signs box10541_4_gram57_run0 0 0 3 6 (158702531986860) false = box10541_4_gram57_left := by decide +kernel

private def box10541_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram57_run0 0 0 3 6 (158702531986860) true).map Grid.toRows)
private def box10541_4_gram57_right : Option (Grid 12) := box10541_4_gram57_rightRows.map Grid.ofRows
private theorem box10541_4_gram57_right_eq : splitChild? row10541Orientation.signs box10541_4_gram57_run0 0 0 3 6 (158702531986860) true = box10541_4_gram57_right := by decide +kernel

private def box10541_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram57_left.bind (run row10541Orientation.signs 12 0x613060737430708381438043904143107263706340314310))).map Grid.toRows)
private def box10541_4_gram58_run0 : Option (Grid 12) := box10541_4_gram58_run0Rows.map Grid.ofRows
private theorem box10541_4_gram58_run0_eq : (box10541_4_gram57_left.bind (run row10541Orientation.signs 12 0x613060737430708381438043904143107263706340314310)) = box10541_4_gram58_run0 := by decide +kernel

private theorem box10541_4_gram58_run : box10541_4_gram57_left.bind (run row10541Orientation.signs 12 0x613060737430708381438043904143107263706340314310) = box10541_4_gram58_run0 :=
  box10541_4_gram58_run0_eq

private def box10541_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram58_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box10541_4_gram58_left : Option (Grid 12) := box10541_4_gram58_leftRows.map Grid.ofRows
private theorem box10541_4_gram58_left_eq : splitChild? row10541Orientation.signs box10541_4_gram58_run0 0 0 4 6 (-158702531986861) false = box10541_4_gram58_left := by decide +kernel

private def box10541_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram58_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box10541_4_gram58_right : Option (Grid 12) := box10541_4_gram58_rightRows.map Grid.ofRows
private theorem box10541_4_gram58_right_eq : splitChild? row10541Orientation.signs box10541_4_gram58_run0 0 0 4 6 (-158702531986861) true = box10541_4_gram58_right := by decide +kernel

private def box10541_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram58_left.bind (run row10541Orientation.signs 5 0x9764749698a4a964a643))).map Grid.toRows)
private def box10541_4_gram59_run0 : Option (Grid 12) := box10541_4_gram59_run0Rows.map Grid.ofRows
private theorem box10541_4_gram59_run0_eq : (box10541_4_gram58_left.bind (run row10541Orientation.signs 5 0x9764749698a4a964a643)) = box10541_4_gram59_run0 := by decide +kernel

private theorem box10541_4_gram59_run : box10541_4_gram58_left.bind (run row10541Orientation.signs 5 0x9764749698a4a964a643) = box10541_4_gram59_run0 :=
  box10541_4_gram59_run0_eq

private def box10541_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram59_run0 0 0 3 6 (135236266643701) false).map Grid.toRows)
private def box10541_4_gram59_left : Option (Grid 12) := box10541_4_gram59_leftRows.map Grid.ofRows
private theorem box10541_4_gram59_left_eq : splitChild? row10541Orientation.signs box10541_4_gram59_run0 0 0 3 6 (135236266643701) false = box10541_4_gram59_left := by decide +kernel

private def box10541_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram59_run0 0 0 3 6 (135236266643701) true).map Grid.toRows)
private def box10541_4_gram59_right : Option (Grid 12) := box10541_4_gram59_rightRows.map Grid.ofRows
private theorem box10541_4_gram59_right_eq : splitChild? row10541Orientation.signs box10541_4_gram59_run0 0 0 3 6 (135236266643701) true = box10541_4_gram59_right := by decide +kernel

private def box10541_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063))).map Grid.toRows)
private def box10541_4_gram60_run0 : Option (Grid 12) := box10541_4_gram60_run0Rows.map Grid.ofRows
private theorem box10541_4_gram60_run0_eq : (box10541_4_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063)) = box10541_4_gram60_run0 := by decide +kernel

private theorem box10541_4_gram60_run : box10541_4_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063) = box10541_4_gram60_run0 :=
  box10541_4_gram60_run0_eq

def box10541_4_gram60 : Tree 12 := .close 8 0xa9809840906292712170a07372637063
private theorem box10541_4_gram60_checked : box10541_4_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram60_run (by decide +kernel)

private def box10541_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram59_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063))).map Grid.toRows)
private def box10541_4_gram61_run0 : Option (Grid 12) := box10541_4_gram61_run0Rows.map Grid.ofRows
private theorem box10541_4_gram61_run0_eq : (box10541_4_gram59_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063)) = box10541_4_gram61_run0 := by decide +kernel

private theorem box10541_4_gram61_run : box10541_4_gram59_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063) = box10541_4_gram61_run0 :=
  box10541_4_gram61_run0_eq

def box10541_4_gram61 : Tree 12 := .close 6 0x809490629271217072637063
private theorem box10541_4_gram61_checked : box10541_4_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram61_run (by decide +kernel)

def box10541_4_gram59 : Tree 12 := .split 5 0x9764749698a4a964a643 3 6 (135236266643701) box10541_4_gram60 box10541_4_gram61
private theorem box10541_4_gram59_checked : box10541_4_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram59_run box10541_4_gram59_left_eq box10541_4_gram59_right_eq box10541_4_gram60_checked box10541_4_gram61_checked

private def box10541_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140))).map Grid.toRows)
private def box10541_4_gram62_run0 : Option (Grid 12) := box10541_4_gram62_run0Rows.map Grid.ofRows
private theorem box10541_4_gram62_run0_eq : (box10541_4_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140)) = box10541_4_gram62_run0 := by decide +kernel

private theorem box10541_4_gram62_run : box10541_4_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140) = box10541_4_gram62_run0 :=
  box10541_4_gram62_run0_eq

def box10541_4_gram62 : Tree 12 := .close 7 0x9084906298719271976197646140
private theorem box10541_4_gram62_checked : box10541_4_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram62_run (by decide +kernel)

def box10541_4_gram58 : Tree 12 := .split 12 0x613060737430708381438043904143107263706340314310 4 6 (-158702531986861) box10541_4_gram59 box10541_4_gram62
private theorem box10541_4_gram58_checked : box10541_4_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram58_run box10541_4_gram58_left_eq box10541_4_gram58_right_eq box10541_4_gram59_checked box10541_4_gram62_checked

private def box10541_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram57_right.bind (run row10541Orientation.signs 11 0x43204296927172612170726064306130327660737063))).map Grid.toRows)
private def box10541_4_gram63_run0 : Option (Grid 12) := box10541_4_gram63_run0Rows.map Grid.ofRows
private theorem box10541_4_gram63_run0_eq : (box10541_4_gram57_right.bind (run row10541Orientation.signs 11 0x43204296927172612170726064306130327660737063)) = box10541_4_gram63_run0 := by decide +kernel

private theorem box10541_4_gram63_run : box10541_4_gram57_right.bind (run row10541Orientation.signs 11 0x43204296927172612170726064306130327660737063) = box10541_4_gram63_run0 :=
  box10541_4_gram63_run0_eq

def box10541_4_gram63 : Tree 12 := .close 11 0x43204296927172612170726064306130327660737063
private theorem box10541_4_gram63_checked : box10541_4_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram63_run (by decide +kernel)

def box10541_4_gram57 : Tree 12 := .split 7 0x7083804340314310403143104031 3 6 (158702531986860) box10541_4_gram58 box10541_4_gram63
private theorem box10541_4_gram57_checked : box10541_4_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram57_run box10541_4_gram57_left_eq box10541_4_gram57_right_eq box10541_4_gram58_checked box10541_4_gram63_checked

def box10541_4_gram41 : Tree 12 := .split 0 0x0 3 4 (91021475471103) box10541_4_gram42 box10541_4_gram57
private theorem box10541_4_gram41_checked : box10541_4_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram41_run box10541_4_gram41_left_eq box10541_4_gram41_right_eq box10541_4_gram42_checked box10541_4_gram57_checked

private def box10541_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram40_right.bind (run row10541Orientation.signs 1 0x4310))).map Grid.toRows)
private def box10541_4_gram64_run0 : Option (Grid 12) := box10541_4_gram64_run0Rows.map Grid.ofRows
private theorem box10541_4_gram64_run0_eq : (box10541_4_gram40_right.bind (run row10541Orientation.signs 1 0x4310)) = box10541_4_gram64_run0 := by decide +kernel

private theorem box10541_4_gram64_run : box10541_4_gram40_right.bind (run row10541Orientation.signs 1 0x4310) = box10541_4_gram64_run0 :=
  box10541_4_gram64_run0_eq

private def box10541_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram64_run0 0 0 3 4 (91021475471103) false).map Grid.toRows)
private def box10541_4_gram64_left : Option (Grid 12) := box10541_4_gram64_leftRows.map Grid.ofRows
private theorem box10541_4_gram64_left_eq : splitChild? row10541Orientation.signs box10541_4_gram64_run0 0 0 3 4 (91021475471103) false = box10541_4_gram64_left := by decide +kernel

private def box10541_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram64_run0 0 0 3 4 (91021475471103) true).map Grid.toRows)
private def box10541_4_gram64_right : Option (Grid 12) := box10541_4_gram64_rightRows.map Grid.ofRows
private theorem box10541_4_gram64_right_eq : splitChild? row10541Orientation.signs box10541_4_gram64_run0 0 0 3 4 (91021475471103) true = box10541_4_gram64_right := by decide +kernel

private def box10541_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380))).map Grid.toRows)
private def box10541_4_gram65_run0 : Option (Grid 12) := box10541_4_gram65_run0Rows.map Grid.ofRows
private theorem box10541_4_gram65_run0_eq : (box10541_4_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380)) = box10541_4_gram65_run0 := by decide +kernel

private theorem box10541_4_gram65_run : box10541_4_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380) = box10541_4_gram65_run0 :=
  box10541_4_gram65_run0_eq

private def box10541_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram65_run0 0 0 3 6 (158702531986860) false).map Grid.toRows)
private def box10541_4_gram65_left : Option (Grid 12) := box10541_4_gram65_leftRows.map Grid.ofRows
private theorem box10541_4_gram65_left_eq : splitChild? row10541Orientation.signs box10541_4_gram65_run0 0 0 3 6 (158702531986860) false = box10541_4_gram65_left := by decide +kernel

private def box10541_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram65_run0 0 0 3 6 (158702531986860) true).map Grid.toRows)
private def box10541_4_gram65_right : Option (Grid 12) := box10541_4_gram65_rightRows.map Grid.ofRows
private theorem box10541_4_gram65_right_eq : splitChild? row10541Orientation.signs box10541_4_gram65_run0 0 0 3 6 (158702531986860) true = box10541_4_gram65_right := by decide +kernel

private def box10541_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram65_left.bind (run row10541Orientation.signs 5 0x40634031436063406043))).map Grid.toRows)
private def box10541_4_gram66_run0 : Option (Grid 12) := box10541_4_gram66_run0Rows.map Grid.ofRows
private theorem box10541_4_gram66_run0_eq : (box10541_4_gram65_left.bind (run row10541Orientation.signs 5 0x40634031436063406043)) = box10541_4_gram66_run0 := by decide +kernel

private theorem box10541_4_gram66_run : box10541_4_gram65_left.bind (run row10541Orientation.signs 5 0x40634031436063406043) = box10541_4_gram66_run0 :=
  box10541_4_gram66_run0_eq

def box10541_4_gram66 : Tree 12 := .close 5 0x40634031436063406043
private theorem box10541_4_gram66_checked : box10541_4_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram66_run (by decide +kernel)

private def box10541_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram65_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_4_gram67_run0 : Option (Grid 12) := box10541_4_gram67_run0Rows.map Grid.ofRows
private theorem box10541_4_gram67_run0_eq : (box10541_4_gram65_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_4_gram67_run0 := by decide +kernel

private theorem box10541_4_gram67_run : box10541_4_gram65_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_4_gram67_run0 :=
  box10541_4_gram67_run0_eq

private def box10541_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram67_run0 0 0 4 6 (-67169725180162) false).map Grid.toRows)
private def box10541_4_gram67_left : Option (Grid 12) := box10541_4_gram67_leftRows.map Grid.ofRows
private theorem box10541_4_gram67_left_eq : splitChild? row10541Orientation.signs box10541_4_gram67_run0 0 0 4 6 (-67169725180162) false = box10541_4_gram67_left := by decide +kernel

private def box10541_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram67_run0 0 0 4 6 (-67169725180162) true).map Grid.toRows)
private def box10541_4_gram67_right : Option (Grid 12) := box10541_4_gram67_rightRows.map Grid.ofRows
private theorem box10541_4_gram67_right_eq : splitChild? row10541Orientation.signs box10541_4_gram67_run0 0 0 4 6 (-67169725180162) true = box10541_4_gram67_right := by decide +kernel

private theorem box10541_4_gram68_run : box10541_4_gram67_left.bind (run row10541Orientation.signs 0 0x0) = box10541_4_gram67_left :=
  run_from_zero row10541Orientation.signs 0 box10541_4_gram67_left

private def box10541_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram67_left 0 0 3 6 (182168797330018) false).map Grid.toRows)
private def box10541_4_gram68_left : Option (Grid 12) := box10541_4_gram68_leftRows.map Grid.ofRows
private theorem box10541_4_gram68_left_eq : splitChild? row10541Orientation.signs box10541_4_gram67_left 0 0 3 6 (182168797330018) false = box10541_4_gram68_left := by decide +kernel

private def box10541_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_4_gram67_left 0 0 3 6 (182168797330018) true).map Grid.toRows)
private def box10541_4_gram68_right : Option (Grid 12) := box10541_4_gram68_rightRows.map Grid.ofRows
private theorem box10541_4_gram68_right_eq : splitChild? row10541Orientation.signs box10541_4_gram67_left 0 0 3 6 (182168797330018) true = box10541_4_gram68_right := by decide +kernel

private def box10541_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043))).map Grid.toRows)
private def box10541_4_gram69_run0 : Option (Grid 12) := box10541_4_gram69_run0Rows.map Grid.ofRows
private theorem box10541_4_gram69_run0_eq : (box10541_4_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043)) = box10541_4_gram69_run0 := by decide +kernel

private theorem box10541_4_gram69_run : box10541_4_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043) = box10541_4_gram69_run0 :=
  box10541_4_gram69_run0_eq

def box10541_4_gram69 : Tree 12 := .close 7 0x9761972121707260613070636043
private theorem box10541_4_gram69_checked : box10541_4_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box10541_4_gram69_run (by decide +kernel)

private def box10541_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063))).map Grid.toRows)
private def box10541_4_gram70_run0 : Option (Grid 12) := box10541_4_gram70_run0Rows.map Grid.ofRows
private theorem box10541_4_gram70_run0_eq : (box10541_4_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063)) = box10541_4_gram70_run0 := by decide +kernel

private theorem box10541_4_gram70_run : box10541_4_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063) = box10541_4_gram70_run0 :=
  box10541_4_gram70_run0_eq

def box10541_4_gram70 : Tree 12 := .close 9 0x769197619721726061302130327660737063
private theorem box10541_4_gram70_checked : box10541_4_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram68_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram70_run (by decide +kernel)

def box10541_4_gram68 : Tree 12 := .split 0 0x0 3 6 (182168797330018) box10541_4_gram69 box10541_4_gram70
private theorem box10541_4_gram68_checked : box10541_4_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram68_run box10541_4_gram68_left_eq box10541_4_gram68_right_eq box10541_4_gram69_checked box10541_4_gram70_checked

private def box10541_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram67_right.bind (run row10541Orientation.signs 3 0x643040636043))).map Grid.toRows)
private def box10541_4_gram71_run0 : Option (Grid 12) := box10541_4_gram71_run0Rows.map Grid.ofRows
private theorem box10541_4_gram71_run0_eq : (box10541_4_gram67_right.bind (run row10541Orientation.signs 3 0x643040636043)) = box10541_4_gram71_run0 := by decide +kernel

private theorem box10541_4_gram71_run : box10541_4_gram67_right.bind (run row10541Orientation.signs 3 0x643040636043) = box10541_4_gram71_run0 :=
  box10541_4_gram71_run0_eq

def box10541_4_gram71 : Tree 12 := .close 3 0x643040636043
private theorem box10541_4_gram71_checked : box10541_4_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram71_run (by decide +kernel)

def box10541_4_gram67 : Tree 12 := .split 1 0x6073 4 6 (-67169725180162) box10541_4_gram68 box10541_4_gram71
private theorem box10541_4_gram67_checked : box10541_4_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram67_run box10541_4_gram67_left_eq box10541_4_gram67_right_eq box10541_4_gram68_checked box10541_4_gram71_checked

def box10541_4_gram65 : Tree 12 := .split 4 0x4031438040314380 3 6 (158702531986860) box10541_4_gram66 box10541_4_gram67
private theorem box10541_4_gram65_checked : box10541_4_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box10541_4_gram65_run box10541_4_gram65_left_eq box10541_4_gram65_right_eq box10541_4_gram66_checked box10541_4_gram67_checked

private def box10541_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram64_right.bind (run row10541Orientation.signs 32 0x609490646073906292714031634021306420431072a84276976474a2904182314231324074302130642060734231403132408230213043107083814380434231403132404310421042764031743043104031))).map Grid.toRows)
private def box10541_4_gram72_run0 : Option (Grid 12) := box10541_4_gram72_run0Rows.map Grid.ofRows
private theorem box10541_4_gram72_run0_eq : (box10541_4_gram64_right.bind (run row10541Orientation.signs 32 0x609490646073906292714031634021306420431072a84276976474a2904182314231324074302130642060734231403132408230213043107083814380434231403132404310421042764031743043104031)) = box10541_4_gram72_run0 := by decide +kernel

private def box10541_4_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_4_gram72_run0.bind (run row10541Orientation.signs 9 0x609490646073906292714031634021306420))).map Grid.toRows)
private def box10541_4_gram72_run32 : Option (Grid 12) := box10541_4_gram72_run32Rows.map Grid.ofRows
private theorem box10541_4_gram72_run32_eq : (box10541_4_gram72_run0.bind (run row10541Orientation.signs 9 0x609490646073906292714031634021306420)) = box10541_4_gram72_run32 := by decide +kernel

private theorem box10541_4_gram72_run : box10541_4_gram64_right.bind (run row10541Orientation.signs 41 0x609490646073906292714031634021306420431072a84276976474a2904182314231324074302130642060734231403132408230213043107083814380434231403132404310421042764031743043104031) = box10541_4_gram72_run32 :=
  run_from_eq row10541Orientation.signs 32 9 0x609490646073906292714031634021306420431072a84276976474a2904182314231324074302130642060734231403132408230213043107083814380434231403132404310421042764031743043104031 box10541_4_gram72_run0_eq (box10541_4_gram72_run32_eq)

def box10541_4_gram72 : Tree 12 := .close 41 0x609490646073906292714031634021306420431072a84276976474a2904182314231324074302130642060734231403132408230213043107083814380434231403132404310421042764031743043104031
private theorem box10541_4_gram72_checked : box10541_4_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_4_gram72_run (by decide +kernel)

def box10541_4_gram64 : Tree 12 := .split 1 0x4310 3 4 (91021475471103) box10541_4_gram65 box10541_4_gram72
private theorem box10541_4_gram64_checked : box10541_4_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram64_run box10541_4_gram64_left_eq box10541_4_gram64_right_eq box10541_4_gram65_checked box10541_4_gram72_checked

def box10541_4_gram40 : Tree 12 := .split 12 0x403143804310403143804310403143804310607340314380 4 6 (-111770001300544) box10541_4_gram41 box10541_4_gram64
private theorem box10541_4_gram40_checked : box10541_4_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_4_gram40_run box10541_4_gram40_left_eq box10541_4_gram40_right_eq box10541_4_gram41_checked box10541_4_gram64_checked

def box10541_4_gram0 : Tree 12 := .split 15 0x3210213032107083213032102130321087a321303210a38787a3a0832130 3 6 (111770001300543) box10541_4_gram1 box10541_4_gram40
private theorem box10541_4_gram0_checked : box10541_4_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_4_start = true :=
  Tree.checkToFrom_split_eq box10541_4_gram0_run box10541_4_gram0_left_eq box10541_4_gram0_right_eq box10541_4_gram1_checked box10541_4_gram40_checked

def box10541_4 : CoherenceTree 12 := .box box10541_4_gram0

theorem box10541_4_checked : box10541_4.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10541_4_gram0)
    box10541_4_start_eq box10541_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

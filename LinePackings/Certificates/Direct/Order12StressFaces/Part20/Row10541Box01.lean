module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10541_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10541_1_start : Option (Grid 12) := box10541_1_startRows.map Grid.ofRows
private theorem box10541_1_start_eq : (some (angleStart row10541Pattern row10541Cuts (204157319045446, 204526754952379))) = box10541_1_start := by decide +kernel

private def box10541_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_start.bind (run row10541Orientation.signs 10 0x321087a3708321303210a38787a3a08321303210))).map Grid.toRows)
private def box10541_1_gram0_run0 : Option (Grid 12) := box10541_1_gram0_run0Rows.map Grid.ofRows
private theorem box10541_1_gram0_run0_eq : (box10541_1_start.bind (run row10541Orientation.signs 10 0x321087a3708321303210a38787a3a08321303210)) = box10541_1_gram0_run0 := by decide +kernel

private theorem box10541_1_gram0_run : box10541_1_start.bind (run row10541Orientation.signs 10 0x321087a3708321303210a38787a3a08321303210) = box10541_1_gram0_run0 :=
  box10541_1_gram0_run0_eq

private def box10541_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram0_run0 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box10541_1_gram0_left : Option (Grid 12) := box10541_1_gram0_leftRows.map Grid.ofRows
private theorem box10541_1_gram0_left_eq : splitChild? row10541Orientation.signs box10541_1_gram0_run0 0 0 3 6 (109603744591009) false = box10541_1_gram0_left := by decide +kernel

private def box10541_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram0_run0 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box10541_1_gram0_right : Option (Grid 12) := box10541_1_gram0_rightRows.map Grid.ofRows
private theorem box10541_1_gram0_right_eq : splitChild? row10541Orientation.signs box10541_1_gram0_run0 0 0 3 6 (109603744591009) true = box10541_1_gram0_right := by decide +kernel

private def box10541_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram0_left.bind (run row10541Orientation.signs 8 0x43804310403143104031438040314380))).map Grid.toRows)
private def box10541_1_gram1_run0 : Option (Grid 12) := box10541_1_gram1_run0Rows.map Grid.ofRows
private theorem box10541_1_gram1_run0_eq : (box10541_1_gram0_left.bind (run row10541Orientation.signs 8 0x43804310403143104031438040314380)) = box10541_1_gram1_run0 := by decide +kernel

private theorem box10541_1_gram1_run : box10541_1_gram0_left.bind (run row10541Orientation.signs 8 0x43804310403143104031438040314380) = box10541_1_gram1_run0 :=
  box10541_1_gram1_run0_eq

private def box10541_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box10541_1_gram1_left : Option (Grid 12) := box10541_1_gram1_leftRows.map Grid.ofRows
private theorem box10541_1_gram1_left_eq : splitChild? row10541Orientation.signs box10541_1_gram1_run0 0 0 4 6 (-109603744591010) false = box10541_1_gram1_left := by decide +kernel

private def box10541_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box10541_1_gram1_right : Option (Grid 12) := box10541_1_gram1_rightRows.map Grid.ofRows
private theorem box10541_1_gram1_right_eq : splitChild? row10541Orientation.signs box10541_1_gram1_run0 0 0 4 6 (-109603744591010) true = box10541_1_gram1_right := by decide +kernel

private theorem box10541_1_gram2_run : box10541_1_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram1_left

private def box10541_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_left 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10541_1_gram2_left : Option (Grid 12) := box10541_1_gram2_leftRows.map Grid.ofRows
private theorem box10541_1_gram2_left_eq : splitChild? row10541Orientation.signs box10541_1_gram1_left 0 0 3 4 (88418218383896) false = box10541_1_gram2_left := by decide +kernel

private def box10541_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_left 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10541_1_gram2_right : Option (Grid 12) := box10541_1_gram2_rightRows.map Grid.ofRows
private theorem box10541_1_gram2_right_eq : splitChild? row10541Orientation.signs box10541_1_gram1_left 0 0 3 4 (88418218383896) true = box10541_1_gram2_right := by decide +kernel

private def box10541_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram2_left.bind (run row10541Orientation.signs 13 0x7430421040314380803140314380814340314380934190414031))).map Grid.toRows)
private def box10541_1_gram3_run0 : Option (Grid 12) := box10541_1_gram3_run0Rows.map Grid.ofRows
private theorem box10541_1_gram3_run0_eq : (box10541_1_gram2_left.bind (run row10541Orientation.signs 13 0x7430421040314380803140314380814340314380934190414031)) = box10541_1_gram3_run0 := by decide +kernel

private theorem box10541_1_gram3_run : box10541_1_gram2_left.bind (run row10541Orientation.signs 13 0x7430421040314380803140314380814340314380934190414031) = box10541_1_gram3_run0 :=
  box10541_1_gram3_run0_eq

private def box10541_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram3_run0 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box10541_1_gram3_left : Option (Grid 12) := box10541_1_gram3_leftRows.map Grid.ofRows
private theorem box10541_1_gram3_left_eq : splitChild? row10541Orientation.signs box10541_1_gram3_run0 0 0 3 6 (62142239410324) false = box10541_1_gram3_left := by decide +kernel

private def box10541_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram3_run0 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box10541_1_gram3_right : Option (Grid 12) := box10541_1_gram3_rightRows.map Grid.ofRows
private theorem box10541_1_gram3_right_eq : splitChild? row10541Orientation.signs box10541_1_gram3_run0 0 0 3 6 (62142239410324) true = box10541_1_gram3_right := by decide +kernel

private def box10541_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043))).map Grid.toRows)
private def box10541_1_gram4_run0 : Option (Grid 12) := box10541_1_gram4_run0Rows.map Grid.ofRows
private theorem box10541_1_gram4_run0_eq : (box10541_1_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043)) = box10541_1_gram4_run0 := by decide +kernel

private theorem box10541_1_gram4_run : box10541_1_gram3_left.bind (run row10541Orientation.signs 5 0x74306173726370636043) = box10541_1_gram4_run0 :=
  box10541_1_gram4_run0_eq

private def box10541_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram4_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram4_left : Option (Grid 12) := box10541_1_gram4_leftRows.map Grid.ofRows
private theorem box10541_1_gram4_left_eq : splitChild? row10541Orientation.signs box10541_1_gram4_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram4_left := by decide +kernel

private def box10541_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram4_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram4_right : Option (Grid 12) := box10541_1_gram4_rightRows.map Grid.ofRows
private theorem box10541_1_gram4_right_eq : splitChild? row10541Orientation.signs box10541_1_gram4_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram4_right := by decide +kernel

private def box10541_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764))).map Grid.toRows)
private def box10541_1_gram5_run0 : Option (Grid 12) := box10541_1_gram5_run0Rows.map Grid.ofRows
private theorem box10541_1_gram5_run0_eq : (box10541_1_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764)) = box10541_1_gram5_run0 := by decide +kernel

private theorem box10541_1_gram5_run : box10541_1_gram4_left.bind (run row10541Orientation.signs 5 0x869498a4a964a6949764) = box10541_1_gram5_run0 :=
  box10541_1_gram5_run0_eq

private def box10541_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram5_run0 0 0 3 6 (38411486819982) false).map Grid.toRows)
private def box10541_1_gram5_left : Option (Grid 12) := box10541_1_gram5_leftRows.map Grid.ofRows
private theorem box10541_1_gram5_left_eq : splitChild? row10541Orientation.signs box10541_1_gram5_run0 0 0 3 6 (38411486819982) false = box10541_1_gram5_left := by decide +kernel

private def box10541_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram5_run0 0 0 3 6 (38411486819982) true).map Grid.toRows)
private def box10541_1_gram5_right : Option (Grid 12) := box10541_1_gram5_rightRows.map Grid.ofRows
private theorem box10541_1_gram5_right_eq : splitChild? row10541Orientation.signs box10541_1_gram5_run0 0 0 3 6 (38411486819982) true = box10541_1_gram5_right := by decide +kernel

private def box10541_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram5_left.bind (run row10541Orientation.signs 17 0x30969376907690849764936460436031403174306130439693766183867370636043))).map Grid.toRows)
private def box10541_1_gram6_run0 : Option (Grid 12) := box10541_1_gram6_run0Rows.map Grid.ofRows
private theorem box10541_1_gram6_run0_eq : (box10541_1_gram5_left.bind (run row10541Orientation.signs 17 0x30969376907690849764936460436031403174306130439693766183867370636043)) = box10541_1_gram6_run0 := by decide +kernel

private theorem box10541_1_gram6_run : box10541_1_gram5_left.bind (run row10541Orientation.signs 17 0x30969376907690849764936460436031403174306130439693766183867370636043) = box10541_1_gram6_run0 :=
  box10541_1_gram6_run0_eq

def box10541_1_gram6 : Tree 12 := .close 17 0x30969376907690849764936460436031403174306130439693766183867370636043
private theorem box10541_1_gram6_checked : box10541_1_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram6_run (by decide +kernel)

private def box10541_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram5_right.bind (run row10541Orientation.signs 12 0x213072633260937697646031743061838673706360436130))).map Grid.toRows)
private def box10541_1_gram7_run0 : Option (Grid 12) := box10541_1_gram7_run0Rows.map Grid.ofRows
private theorem box10541_1_gram7_run0_eq : (box10541_1_gram5_right.bind (run row10541Orientation.signs 12 0x213072633260937697646031743061838673706360436130)) = box10541_1_gram7_run0 := by decide +kernel

private theorem box10541_1_gram7_run : box10541_1_gram5_right.bind (run row10541Orientation.signs 12 0x213072633260937697646031743061838673706360436130) = box10541_1_gram7_run0 :=
  box10541_1_gram7_run0_eq

private def box10541_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram7_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box10541_1_gram7_left : Option (Grid 12) := box10541_1_gram7_leftRows.map Grid.ofRows
private theorem box10541_1_gram7_left_eq : splitChild? row10541Orientation.signs box10541_1_gram7_run0 0 0 4 6 (-180796002362037) false = box10541_1_gram7_left := by decide +kernel

private def box10541_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram7_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box10541_1_gram7_right : Option (Grid 12) := box10541_1_gram7_rightRows.map Grid.ofRows
private theorem box10541_1_gram7_right_eq : splitChild? row10541Orientation.signs box10541_1_gram7_run0 0 0 4 6 (-180796002362037) true = box10541_1_gram7_right := by decide +kernel

private def box10541_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram7_left.bind (run row10541Orientation.signs 11 0x90629271976190316031937661a4a694a194a9649764))).map Grid.toRows)
private def box10541_1_gram8_run0 : Option (Grid 12) := box10541_1_gram8_run0Rows.map Grid.ofRows
private theorem box10541_1_gram8_run0_eq : (box10541_1_gram7_left.bind (run row10541Orientation.signs 11 0x90629271976190316031937661a4a694a194a9649764)) = box10541_1_gram8_run0 := by decide +kernel

private theorem box10541_1_gram8_run : box10541_1_gram7_left.bind (run row10541Orientation.signs 11 0x90629271976190316031937661a4a694a194a9649764) = box10541_1_gram8_run0 :=
  box10541_1_gram8_run0_eq

def box10541_1_gram8 : Tree 12 := .close 11 0x90629271976190316031937661a4a694a194a9649764
private theorem box10541_1_gram8_checked : box10541_1_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram8_run (by decide +kernel)

private def box10541_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram7_right.bind (run row10541Orientation.signs 2 0x63949364))).map Grid.toRows)
private def box10541_1_gram9_run0 : Option (Grid 12) := box10541_1_gram9_run0Rows.map Grid.ofRows
private theorem box10541_1_gram9_run0_eq : (box10541_1_gram7_right.bind (run row10541Orientation.signs 2 0x63949364)) = box10541_1_gram9_run0 := by decide +kernel

private theorem box10541_1_gram9_run : box10541_1_gram7_right.bind (run row10541Orientation.signs 2 0x63949364) = box10541_1_gram9_run0 :=
  box10541_1_gram9_run0_eq

def box10541_1_gram9 : Tree 12 := .close 2 0x63949364
private theorem box10541_1_gram9_checked : box10541_1_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram9_run (by decide +kernel)

def box10541_1_gram7 : Tree 12 := .split 12 0x213072633260937697646031743061838673706360436130 4 6 (-180796002362037) box10541_1_gram8 box10541_1_gram9
private theorem box10541_1_gram7_checked : box10541_1_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram7_run box10541_1_gram7_left_eq box10541_1_gram7_right_eq box10541_1_gram8_checked box10541_1_gram9_checked

def box10541_1_gram5 : Tree 12 := .split 5 0x869498a4a964a6949764 3 6 (38411486819982) box10541_1_gram6 box10541_1_gram7
private theorem box10541_1_gram5_checked : box10541_1_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram5_run box10541_1_gram5_left_eq box10541_1_gram5_right_eq box10541_1_gram6_checked box10541_1_gram7_checked

private def box10541_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram4_right.bind (run row10541Orientation.signs 22 0x2193926393629341324192312130432042103210426332402140213093769764426332407430427670636043))).map Grid.toRows)
private def box10541_1_gram10_run0 : Option (Grid 12) := box10541_1_gram10_run0Rows.map Grid.ofRows
private theorem box10541_1_gram10_run0_eq : (box10541_1_gram4_right.bind (run row10541Orientation.signs 22 0x2193926393629341324192312130432042103210426332402140213093769764426332407430427670636043)) = box10541_1_gram10_run0 := by decide +kernel

private theorem box10541_1_gram10_run : box10541_1_gram4_right.bind (run row10541Orientation.signs 22 0x2193926393629341324192312130432042103210426332402140213093769764426332407430427670636043) = box10541_1_gram10_run0 :=
  box10541_1_gram10_run0_eq

def box10541_1_gram10 : Tree 12 := .close 22 0x2193926393629341324192312130432042103210426332402140213093769764426332407430427670636043
private theorem box10541_1_gram10_checked : box10541_1_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram10_run (by decide +kernel)

def box10541_1_gram4 : Tree 12 := .split 5 0x74306173726370636043 4 6 (-157065249771695) box10541_1_gram5 box10541_1_gram10
private theorem box10541_1_gram4_checked : box10541_1_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram4_run box10541_1_gram4_left_eq box10541_1_gram4_right_eq box10541_1_gram5_checked box10541_1_gram10_checked

private theorem box10541_1_gram11_run : box10541_1_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram3_right

private def box10541_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram3_right 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram11_left : Option (Grid 12) := box10541_1_gram11_leftRows.map Grid.ofRows
private theorem box10541_1_gram11_left_eq : splitChild? row10541Orientation.signs box10541_1_gram3_right 0 0 4 6 (-157065249771695) false = box10541_1_gram11_left := by decide +kernel

private def box10541_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram3_right 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram11_right : Option (Grid 12) := box10541_1_gram11_rightRows.map Grid.ofRows
private theorem box10541_1_gram11_right_eq : splitChild? row10541Orientation.signs box10541_1_gram3_right 0 0 4 6 (-157065249771695) true = box10541_1_gram11_right := by decide +kernel

private def box10541_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram11_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194))).map Grid.toRows)
private def box10541_1_gram12_run0 : Option (Grid 12) := box10541_1_gram12_run0Rows.map Grid.ofRows
private theorem box10541_1_gram12_run0_eq : (box10541_1_gram11_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194)) = box10541_1_gram12_run0 := by decide +kernel

private theorem box10541_1_gram12_run : box10541_1_gram11_left.bind (run row10541Orientation.signs 5 0x98a4a9647496a6946194) = box10541_1_gram12_run0 :=
  box10541_1_gram12_run0_eq

private def box10541_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram12_run0 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box10541_1_gram12_left : Option (Grid 12) := box10541_1_gram12_leftRows.map Grid.ofRows
private theorem box10541_1_gram12_left_eq : splitChild? row10541Orientation.signs box10541_1_gram12_run0 0 0 3 6 (85872992000666) false = box10541_1_gram12_left := by decide +kernel

private def box10541_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram12_run0 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box10541_1_gram12_right : Option (Grid 12) := box10541_1_gram12_rightRows.map Grid.ofRows
private theorem box10541_1_gram12_right_eq : splitChild? row10541Orientation.signs box10541_1_gram12_run0 0 0 3 6 (85872992000666) true = box10541_1_gram12_right := by decide +kernel

private def box10541_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram12_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_1_gram13_run0 : Option (Grid 12) := box10541_1_gram13_run0Rows.map Grid.ofRows
private theorem box10541_1_gram13_run0_eq : (box10541_1_gram12_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_1_gram13_run0 := by decide +kernel

private theorem box10541_1_gram13_run : box10541_1_gram12_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_1_gram13_run0 :=
  box10541_1_gram13_run0_eq

private def box10541_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram13_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box10541_1_gram13_left : Option (Grid 12) := box10541_1_gram13_leftRows.map Grid.ofRows
private theorem box10541_1_gram13_left_eq : splitChild? row10541Orientation.signs box10541_1_gram13_run0 0 0 4 6 (-180796002362037) false = box10541_1_gram13_left := by decide +kernel

private def box10541_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram13_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box10541_1_gram13_right : Option (Grid 12) := box10541_1_gram13_rightRows.map Grid.ofRows
private theorem box10541_1_gram13_right_eq : splitChild? row10541Orientation.signs box10541_1_gram13_run0 0 0 4 6 (-180796002362037) true = box10541_1_gram13_right := by decide +kernel

private def box10541_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram13_left.bind (run row10541Orientation.signs 14 0x4396936493614396937661a4a194a964976461837496a69486946194))).map Grid.toRows)
private def box10541_1_gram14_run0 : Option (Grid 12) := box10541_1_gram14_run0Rows.map Grid.ofRows
private theorem box10541_1_gram14_run0_eq : (box10541_1_gram13_left.bind (run row10541Orientation.signs 14 0x4396936493614396937661a4a194a964976461837496a69486946194)) = box10541_1_gram14_run0 := by decide +kernel

private theorem box10541_1_gram14_run : box10541_1_gram13_left.bind (run row10541Orientation.signs 14 0x4396936493614396937661a4a194a964976461837496a69486946194) = box10541_1_gram14_run0 :=
  box10541_1_gram14_run0_eq

def box10541_1_gram14 : Tree 12 := .close 14 0x4396936493614396937661a4a194a964976461837496a69486946194
private theorem box10541_1_gram14_checked : box10541_1_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram14_run (by decide +kernel)

private def box10541_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram13_right.bind (run row10541Orientation.signs 11 0x93646493936292719761326061a4a194a96497646043))).map Grid.toRows)
private def box10541_1_gram15_run0 : Option (Grid 12) := box10541_1_gram15_run0Rows.map Grid.ofRows
private theorem box10541_1_gram15_run0_eq : (box10541_1_gram13_right.bind (run row10541Orientation.signs 11 0x93646493936292719761326061a4a194a96497646043)) = box10541_1_gram15_run0 := by decide +kernel

private theorem box10541_1_gram15_run : box10541_1_gram13_right.bind (run row10541Orientation.signs 11 0x93646493936292719761326061a4a194a96497646043) = box10541_1_gram15_run0 :=
  box10541_1_gram15_run0_eq

def box10541_1_gram15 : Tree 12 := .close 11 0x93646493936292719761326061a4a194a96497646043
private theorem box10541_1_gram15_checked : box10541_1_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram15_run (by decide +kernel)

def box10541_1_gram13 : Tree 12 := .split 2 0x86737263 4 6 (-180796002362037) box10541_1_gram14 box10541_1_gram15
private theorem box10541_1_gram13_checked : box10541_1_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram13_run box10541_1_gram13_left_eq box10541_1_gram13_right_eq box10541_1_gram14_checked box10541_1_gram15_checked

private def box10541_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram12_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_1_gram16_run0 : Option (Grid 12) := box10541_1_gram16_run0Rows.map Grid.ofRows
private theorem box10541_1_gram16_run0_eq : (box10541_1_gram12_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_1_gram16_run0 := by decide +kernel

private theorem box10541_1_gram16_run : box10541_1_gram12_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_1_gram16_run0 :=
  box10541_1_gram16_run0_eq

private def box10541_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram16_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box10541_1_gram16_left : Option (Grid 12) := box10541_1_gram16_leftRows.map Grid.ofRows
private theorem box10541_1_gram16_left_eq : splitChild? row10541Orientation.signs box10541_1_gram16_run0 0 0 4 6 (-180796002362037) false = box10541_1_gram16_left := by decide +kernel

private def box10541_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram16_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box10541_1_gram16_right : Option (Grid 12) := box10541_1_gram16_rightRows.map Grid.ofRows
private theorem box10541_1_gram16_right_eq : splitChild? row10541Orientation.signs box10541_1_gram16_run0 0 0 4 6 (-180796002362037) true = box10541_1_gram16_right := by decide +kernel

private def box10541_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram16_left.bind (run row10541Orientation.signs 17 0x906260329271324021303210429621969084927198a461a4a194a96497647496a694))).map Grid.toRows)
private def box10541_1_gram17_run0 : Option (Grid 12) := box10541_1_gram17_run0Rows.map Grid.ofRows
private theorem box10541_1_gram17_run0_eq : (box10541_1_gram16_left.bind (run row10541Orientation.signs 17 0x906260329271324021303210429621969084927198a461a4a194a96497647496a694)) = box10541_1_gram17_run0 := by decide +kernel

private theorem box10541_1_gram17_run : box10541_1_gram16_left.bind (run row10541Orientation.signs 17 0x906260329271324021303210429621969084927198a461a4a194a96497647496a694) = box10541_1_gram17_run0 :=
  box10541_1_gram17_run0_eq

def box10541_1_gram17 : Tree 12 := .close 17 0x906260329271324021303210429621969084927198a461a4a194a96497647496a694
private theorem box10541_1_gram17_checked : box10541_1_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram17_run (by decide +kernel)

private def box10541_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram16_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764))).map Grid.toRows)
private def box10541_1_gram18_run0 : Option (Grid 12) := box10541_1_gram18_run0Rows.map Grid.ofRows
private theorem box10541_1_gram18_run0_eq : (box10541_1_gram16_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764)) = box10541_1_gram18_run0 := by decide +kernel

private theorem box10541_1_gram18_run : box10541_1_gram16_right.bind (run row10541Orientation.signs 13 0x90849062603298313240429693769271976161a4a194a9649764) = box10541_1_gram18_run0 :=
  box10541_1_gram18_run0_eq

def box10541_1_gram18 : Tree 12 := .close 13 0x90849062603298313240429693769271976161a4a194a9649764
private theorem box10541_1_gram18_checked : box10541_1_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram18_run (by decide +kernel)

def box10541_1_gram16 : Tree 12 := .split 1 0x7263 4 6 (-180796002362037) box10541_1_gram17 box10541_1_gram18
private theorem box10541_1_gram16_checked : box10541_1_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram16_run box10541_1_gram16_left_eq box10541_1_gram16_right_eq box10541_1_gram17_checked box10541_1_gram18_checked

def box10541_1_gram12 : Tree 12 := .split 5 0x98a4a9647496a6946194 3 6 (85872992000666) box10541_1_gram13 box10541_1_gram16
private theorem box10541_1_gram12_checked : box10541_1_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram12_run box10541_1_gram12_left_eq box10541_1_gram12_right_eq box10541_1_gram13_checked box10541_1_gram16_checked

private theorem box10541_1_gram19_run : box10541_1_gram11_right.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram11_right :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram11_right

private def box10541_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram11_right 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box10541_1_gram19_left : Option (Grid 12) := box10541_1_gram19_leftRows.map Grid.ofRows
private theorem box10541_1_gram19_left_eq : splitChild? row10541Orientation.signs box10541_1_gram11_right 0 0 3 6 (85872992000666) false = box10541_1_gram19_left := by decide +kernel

private def box10541_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram11_right 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box10541_1_gram19_right : Option (Grid 12) := box10541_1_gram19_rightRows.map Grid.ofRows
private theorem box10541_1_gram19_right_eq : splitChild? row10541Orientation.signs box10541_1_gram11_right 0 0 3 6 (85872992000666) true = box10541_1_gram19_right := by decide +kernel

private def box10541_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram19_left.bind (run row10541Orientation.signs 12 0x109393629062927197619764726332607430613070636043))).map Grid.toRows)
private def box10541_1_gram20_run0 : Option (Grid 12) := box10541_1_gram20_run0Rows.map Grid.ofRows
private theorem box10541_1_gram20_run0_eq : (box10541_1_gram19_left.bind (run row10541Orientation.signs 12 0x109393629062927197619764726332607430613070636043)) = box10541_1_gram20_run0 := by decide +kernel

private theorem box10541_1_gram20_run : box10541_1_gram19_left.bind (run row10541Orientation.signs 12 0x109393629062927197619764726332607430613070636043) = box10541_1_gram20_run0 :=
  box10541_1_gram20_run0_eq

def box10541_1_gram20 : Tree 12 := .close 12 0x109393629062927197619764726332607430613070636043
private theorem box10541_1_gram20_checked : box10541_1_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram20_run (by decide +kernel)

private def box10541_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram19_right.bind (run row10541Orientation.signs 11 0x90849062987192719761613097646043607374637263))).map Grid.toRows)
private def box10541_1_gram21_run0 : Option (Grid 12) := box10541_1_gram21_run0Rows.map Grid.ofRows
private theorem box10541_1_gram21_run0_eq : (box10541_1_gram19_right.bind (run row10541Orientation.signs 11 0x90849062987192719761613097646043607374637263)) = box10541_1_gram21_run0 := by decide +kernel

private theorem box10541_1_gram21_run : box10541_1_gram19_right.bind (run row10541Orientation.signs 11 0x90849062987192719761613097646043607374637263) = box10541_1_gram21_run0 :=
  box10541_1_gram21_run0_eq

def box10541_1_gram21 : Tree 12 := .close 11 0x90849062987192719761613097646043607374637263
private theorem box10541_1_gram21_checked : box10541_1_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram21_run (by decide +kernel)

def box10541_1_gram19 : Tree 12 := .split 0 0x0 3 6 (85872992000666) box10541_1_gram20 box10541_1_gram21
private theorem box10541_1_gram19_checked : box10541_1_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram19_run box10541_1_gram19_left_eq box10541_1_gram19_right_eq box10541_1_gram20_checked box10541_1_gram21_checked

def box10541_1_gram11 : Tree 12 := .split 0 0x0 4 6 (-157065249771695) box10541_1_gram12 box10541_1_gram19
private theorem box10541_1_gram11_checked : box10541_1_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram11_run box10541_1_gram11_left_eq box10541_1_gram11_right_eq box10541_1_gram12_checked box10541_1_gram19_checked

def box10541_1_gram3 : Tree 12 := .split 13 0x7430421040314380803140314380814340314380934190414031 3 6 (62142239410324) box10541_1_gram4 box10541_1_gram11
private theorem box10541_1_gram3_checked : box10541_1_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram3_run box10541_1_gram3_left_eq box10541_1_gram3_right_eq box10541_1_gram4_checked box10541_1_gram11_checked

private def box10541_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box10541_1_gram22_run0 : Option (Grid 12) := box10541_1_gram22_run0Rows.map Grid.ofRows
private theorem box10541_1_gram22_run0_eq : (box10541_1_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031)) = box10541_1_gram22_run0 := by decide +kernel

private theorem box10541_1_gram22_run : box10541_1_gram2_right.bind (run row10541Orientation.signs 5 0x40314310403143104031) = box10541_1_gram22_run0 :=
  box10541_1_gram22_run0_eq

private def box10541_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram22_run0 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box10541_1_gram22_left : Option (Grid 12) := box10541_1_gram22_leftRows.map Grid.ofRows
private theorem box10541_1_gram22_left_eq : splitChild? row10541Orientation.signs box10541_1_gram22_run0 0 0 3 6 (62142239410324) false = box10541_1_gram22_left := by decide +kernel

private def box10541_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram22_run0 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box10541_1_gram22_right : Option (Grid 12) := box10541_1_gram22_rightRows.map Grid.ofRows
private theorem box10541_1_gram22_right_eq : splitChild? row10541Orientation.signs box10541_1_gram22_run0 0 0 3 6 (62142239410324) true = box10541_1_gram22_right := by decide +kernel

private def box10541_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram22_left.bind (run row10541Orientation.signs 12 0x603293419041326074304310706360436032403143106173))).map Grid.toRows)
private def box10541_1_gram23_run0 : Option (Grid 12) := box10541_1_gram23_run0Rows.map Grid.ofRows
private theorem box10541_1_gram23_run0_eq : (box10541_1_gram22_left.bind (run row10541Orientation.signs 12 0x603293419041326074304310706360436032403143106173)) = box10541_1_gram23_run0 := by decide +kernel

private theorem box10541_1_gram23_run : box10541_1_gram22_left.bind (run row10541Orientation.signs 12 0x603293419041326074304310706360436032403143106173) = box10541_1_gram23_run0 :=
  box10541_1_gram23_run0_eq

private def box10541_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram23_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram23_left : Option (Grid 12) := box10541_1_gram23_leftRows.map Grid.ofRows
private theorem box10541_1_gram23_left_eq : splitChild? row10541Orientation.signs box10541_1_gram23_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram23_left := by decide +kernel

private def box10541_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram23_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram23_right : Option (Grid 12) := box10541_1_gram23_rightRows.map Grid.ofRows
private theorem box10541_1_gram23_right_eq : splitChild? row10541Orientation.signs box10541_1_gram23_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram23_right := by decide +kernel

private def box10541_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram23_left.bind (run row10541Orientation.signs 10 0x9364649393629271976132606140976460432130))).map Grid.toRows)
private def box10541_1_gram24_run0 : Option (Grid 12) := box10541_1_gram24_run0Rows.map Grid.ofRows
private theorem box10541_1_gram24_run0_eq : (box10541_1_gram23_left.bind (run row10541Orientation.signs 10 0x9364649393629271976132606140976460432130)) = box10541_1_gram24_run0 := by decide +kernel

private theorem box10541_1_gram24_run : box10541_1_gram23_left.bind (run row10541Orientation.signs 10 0x9364649393629271976132606140976460432130) = box10541_1_gram24_run0 :=
  box10541_1_gram24_run0_eq

def box10541_1_gram24 : Tree 12 := .close 10 0x9364649393629271976132606140976460432130
private theorem box10541_1_gram24_checked : box10541_1_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram24_run (by decide +kernel)

private def box10541_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341643163406140))).map Grid.toRows)
private def box10541_1_gram25_run0 : Option (Grid 12) := box10541_1_gram25_run0Rows.map Grid.ofRows
private theorem box10541_1_gram25_run0_eq : (box10541_1_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341643163406140)) = box10541_1_gram25_run0 := by decide +kernel

private theorem box10541_1_gram25_run : box10541_1_gram23_right.bind (run row10541Orientation.signs 8 0x90626032927197616341643163406140) = box10541_1_gram25_run0 :=
  box10541_1_gram25_run0_eq

def box10541_1_gram25 : Tree 12 := .close 8 0x90626032927197616341643163406140
private theorem box10541_1_gram25_checked : box10541_1_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram25_run (by decide +kernel)

def box10541_1_gram23 : Tree 12 := .split 12 0x603293419041326074304310706360436032403143106173 4 6 (-157065249771695) box10541_1_gram24 box10541_1_gram25
private theorem box10541_1_gram23_checked : box10541_1_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram23_run box10541_1_gram23_left_eq box10541_1_gram23_right_eq box10541_1_gram24_checked box10541_1_gram25_checked

private def box10541_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram22_right.bind (run row10541Orientation.signs 13 0x60738143a0438043403143107083804390414031431040314310))).map Grid.toRows)
private def box10541_1_gram26_run0 : Option (Grid 12) := box10541_1_gram26_run0Rows.map Grid.ofRows
private theorem box10541_1_gram26_run0_eq : (box10541_1_gram22_right.bind (run row10541Orientation.signs 13 0x60738143a0438043403143107083804390414031431040314310)) = box10541_1_gram26_run0 := by decide +kernel

private theorem box10541_1_gram26_run : box10541_1_gram22_right.bind (run row10541Orientation.signs 13 0x60738143a0438043403143107083804390414031431040314310) = box10541_1_gram26_run0 :=
  box10541_1_gram26_run0_eq

private def box10541_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram26_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram26_left : Option (Grid 12) := box10541_1_gram26_leftRows.map Grid.ofRows
private theorem box10541_1_gram26_left_eq : splitChild? row10541Orientation.signs box10541_1_gram26_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram26_left := by decide +kernel

private def box10541_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram26_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram26_right : Option (Grid 12) := box10541_1_gram26_rightRows.map Grid.ofRows
private theorem box10541_1_gram26_right_eq : splitChild? row10541Orientation.signs box10541_1_gram26_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram26_right := by decide +kernel

private def box10541_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram26_left.bind (run row10541Orientation.signs 10 0x60a88673869493849084a04198a4a194a964a694))).map Grid.toRows)
private def box10541_1_gram27_run0 : Option (Grid 12) := box10541_1_gram27_run0Rows.map Grid.ofRows
private theorem box10541_1_gram27_run0_eq : (box10541_1_gram26_left.bind (run row10541Orientation.signs 10 0x60a88673869493849084a04198a4a194a964a694)) = box10541_1_gram27_run0 := by decide +kernel

private theorem box10541_1_gram27_run : box10541_1_gram26_left.bind (run row10541Orientation.signs 10 0x60a88673869493849084a04198a4a194a964a694) = box10541_1_gram27_run0 :=
  box10541_1_gram27_run0_eq

private def box10541_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram27_run0 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box10541_1_gram27_left : Option (Grid 12) := box10541_1_gram27_leftRows.map Grid.ofRows
private theorem box10541_1_gram27_left_eq : splitChild? row10541Orientation.signs box10541_1_gram27_run0 0 0 3 6 (85872992000666) false = box10541_1_gram27_left := by decide +kernel

private def box10541_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram27_run0 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box10541_1_gram27_right : Option (Grid 12) := box10541_1_gram27_rightRows.map Grid.ofRows
private theorem box10541_1_gram27_right_eq : splitChild? row10541Orientation.signs box10541_1_gram27_run0 0 0 3 6 (85872992000666) true = box10541_1_gram27_right := by decide +kernel

private def box10541_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram27_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043))).map Grid.toRows)
private def box10541_1_gram28_run0 : Option (Grid 12) := box10541_1_gram28_run0Rows.map Grid.ofRows
private theorem box10541_1_gram28_run0_eq : (box10541_1_gram27_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043)) = box10541_1_gram28_run0 := by decide +kernel

private theorem box10541_1_gram28_run : box10541_1_gram27_left.bind (run row10541Orientation.signs 11 0x90439362906292719761326061406183726361436043) = box10541_1_gram28_run0 :=
  box10541_1_gram28_run0_eq

def box10541_1_gram28 : Tree 12 := .close 11 0x90439362906292719761326061406183726361436043
private theorem box10541_1_gram28_checked : box10541_1_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram28_run (by decide +kernel)

private def box10541_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram27_right.bind (run row10541Orientation.signs 4 0x7430607372637063))).map Grid.toRows)
private def box10541_1_gram29_run0 : Option (Grid 12) := box10541_1_gram29_run0Rows.map Grid.ofRows
private theorem box10541_1_gram29_run0_eq : (box10541_1_gram27_right.bind (run row10541Orientation.signs 4 0x7430607372637063)) = box10541_1_gram29_run0 := by decide +kernel

private theorem box10541_1_gram29_run : box10541_1_gram27_right.bind (run row10541Orientation.signs 4 0x7430607372637063) = box10541_1_gram29_run0 :=
  box10541_1_gram29_run0_eq

private def box10541_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram29_run0 0 0 4 6 (-180796002362037) false).map Grid.toRows)
private def box10541_1_gram29_left : Option (Grid 12) := box10541_1_gram29_leftRows.map Grid.ofRows
private theorem box10541_1_gram29_left_eq : splitChild? row10541Orientation.signs box10541_1_gram29_run0 0 0 4 6 (-180796002362037) false = box10541_1_gram29_left := by decide +kernel

private def box10541_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram29_run0 0 0 4 6 (-180796002362037) true).map Grid.toRows)
private def box10541_1_gram29_right : Option (Grid 12) := box10541_1_gram29_rightRows.map Grid.ofRows
private theorem box10541_1_gram29_right_eq : splitChild? row10541Orientation.signs box10541_1_gram29_run0 0 0 4 6 (-180796002362037) true = box10541_1_gram29_right := by decide +kernel

private def box10541_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram29_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a194a9649764a643))).map Grid.toRows)
private def box10541_1_gram30_run0 : Option (Grid 12) := box10541_1_gram30_run0Rows.map Grid.ofRows
private theorem box10541_1_gram30_run0_eq : (box10541_1_gram29_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a194a9649764a643)) = box10541_1_gram30_run0 := by decide +kernel

private theorem box10541_1_gram30_run : box10541_1_gram29_left.bind (run row10541Orientation.signs 11 0x9084906298719271976161a4a694a194a9649764a643) = box10541_1_gram30_run0 :=
  box10541_1_gram30_run0_eq

def box10541_1_gram30 : Tree 12 := .close 11 0x9084906298719271976161a4a694a194a9649764a643
private theorem box10541_1_gram30_checked : box10541_1_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram30_run (by decide +kernel)

private def box10541_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram29_right.bind (run row10541Orientation.signs 7 0x9062927172609764746370636043))).map Grid.toRows)
private def box10541_1_gram31_run0 : Option (Grid 12) := box10541_1_gram31_run0Rows.map Grid.ofRows
private theorem box10541_1_gram31_run0_eq : (box10541_1_gram29_right.bind (run row10541Orientation.signs 7 0x9062927172609764746370636043)) = box10541_1_gram31_run0 := by decide +kernel

private theorem box10541_1_gram31_run : box10541_1_gram29_right.bind (run row10541Orientation.signs 7 0x9062927172609764746370636043) = box10541_1_gram31_run0 :=
  box10541_1_gram31_run0_eq

def box10541_1_gram31 : Tree 12 := .close 7 0x9062927172609764746370636043
private theorem box10541_1_gram31_checked : box10541_1_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram31_run (by decide +kernel)

def box10541_1_gram29 : Tree 12 := .split 4 0x7430607372637063 4 6 (-180796002362037) box10541_1_gram30 box10541_1_gram31
private theorem box10541_1_gram29_checked : box10541_1_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram29_run box10541_1_gram29_left_eq box10541_1_gram29_right_eq box10541_1_gram30_checked box10541_1_gram31_checked

def box10541_1_gram27 : Tree 12 := .split 10 0x60a88673869493849084a04198a4a194a964a694 3 6 (85872992000666) box10541_1_gram28 box10541_1_gram29
private theorem box10541_1_gram27_checked : box10541_1_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram27_run box10541_1_gram27_left_eq box10541_1_gram27_right_eq box10541_1_gram28_checked box10541_1_gram29_checked

private def box10541_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram26_right.bind (run row10541Orientation.signs 3 0x634064306043))).map Grid.toRows)
private def box10541_1_gram32_run0 : Option (Grid 12) := box10541_1_gram32_run0Rows.map Grid.ofRows
private theorem box10541_1_gram32_run0_eq : (box10541_1_gram26_right.bind (run row10541Orientation.signs 3 0x634064306043)) = box10541_1_gram32_run0 := by decide +kernel

private theorem box10541_1_gram32_run : box10541_1_gram26_right.bind (run row10541Orientation.signs 3 0x634064306043) = box10541_1_gram32_run0 :=
  box10541_1_gram32_run0_eq

def box10541_1_gram32 : Tree 12 := .close 3 0x634064306043
private theorem box10541_1_gram32_checked : box10541_1_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram32_run (by decide +kernel)

def box10541_1_gram26 : Tree 12 := .split 13 0x60738143a0438043403143107083804390414031431040314310 4 6 (-157065249771695) box10541_1_gram27 box10541_1_gram32
private theorem box10541_1_gram26_checked : box10541_1_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram26_run box10541_1_gram26_left_eq box10541_1_gram26_right_eq box10541_1_gram27_checked box10541_1_gram32_checked

def box10541_1_gram22 : Tree 12 := .split 5 0x40314310403143104031 3 6 (62142239410324) box10541_1_gram23 box10541_1_gram26
private theorem box10541_1_gram22_checked : box10541_1_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram22_run box10541_1_gram22_left_eq box10541_1_gram22_right_eq box10541_1_gram23_checked box10541_1_gram26_checked

def box10541_1_gram2 : Tree 12 := .split 0 0x0 3 4 (88418218383896) box10541_1_gram3 box10541_1_gram22
private theorem box10541_1_gram2_checked : box10541_1_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram2_run box10541_1_gram2_left_eq box10541_1_gram2_right_eq box10541_1_gram3_checked box10541_1_gram22_checked

private theorem box10541_1_gram33_run : box10541_1_gram1_right.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram1_right :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram1_right

private def box10541_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_right 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10541_1_gram33_left : Option (Grid 12) := box10541_1_gram33_leftRows.map Grid.ofRows
private theorem box10541_1_gram33_left_eq : splitChild? row10541Orientation.signs box10541_1_gram1_right 0 0 3 4 (88418218383896) false = box10541_1_gram33_left := by decide +kernel

private def box10541_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram1_right 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10541_1_gram33_right : Option (Grid 12) := box10541_1_gram33_rightRows.map Grid.ofRows
private theorem box10541_1_gram33_right_eq : splitChild? row10541Orientation.signs box10541_1_gram1_right 0 0 3 4 (88418218383896) true = box10541_1_gram33_right := by decide +kernel

private def box10541_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram33_left.bind (run row10541Orientation.signs 32 0x4320426363403240643042104276726360436032726063403240743021304210427672637063604360326340324074302130427672634031438072606340324042104276726370636043803140314380726032606340743021307063814360438031403143803260634081438043604340314380634060434031))).map Grid.toRows)
private def box10541_1_gram34_run0 : Option (Grid 12) := box10541_1_gram34_run0Rows.map Grid.ofRows
private theorem box10541_1_gram34_run0_eq : (box10541_1_gram33_left.bind (run row10541Orientation.signs 32 0x4320426363403240643042104276726360436032726063403240743021304210427672637063604360326340324074302130427672634031438072606340324042104276726370636043803140314380726032606340743021307063814360438031403143803260634081438043604340314380634060434031)) = box10541_1_gram34_run0 := by decide +kernel

private def box10541_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram34_run0.bind (run row10541Orientation.signs 29 0x43204263634032406430421042767263604360327260634032407430213042104276726370636043603263403240743021304276726340314380))).map Grid.toRows)
private def box10541_1_gram34_run32 : Option (Grid 12) := box10541_1_gram34_run32Rows.map Grid.ofRows
private theorem box10541_1_gram34_run32_eq : (box10541_1_gram34_run0.bind (run row10541Orientation.signs 29 0x43204263634032406430421042767263604360327260634032407430213042104276726370636043603263403240743021304276726340314380)) = box10541_1_gram34_run32 := by decide +kernel

private theorem box10541_1_gram34_run : box10541_1_gram33_left.bind (run row10541Orientation.signs 61 0x4320426363403240643042104276726360436032726063403240743021304210427672637063604360326340324074302130427672634031438072606340324042104276726370636043803140314380726032606340743021307063814360438031403143803260634081438043604340314380634060434031) = box10541_1_gram34_run32 :=
  run_from_eq row10541Orientation.signs 32 29 0x4320426363403240643042104276726360436032726063403240743021304210427672637063604360326340324074302130427672634031438072606340324042104276726370636043803140314380726032606340743021307063814360438031403143803260634081438043604340314380634060434031 box10541_1_gram34_run0_eq (box10541_1_gram34_run32_eq)

def box10541_1_gram34 : Tree 12 := .close 61 0x4320426363403240643042104276726360436032726063403240743021304210427672637063604360326340324074302130427672634031438072606340324042104276726370636043803140314380726032606340743021307063814360438031403143803260634081438043604340314380634060434031
private theorem box10541_1_gram34_checked : box10541_1_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram34_run (by decide +kernel)

private def box10541_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram33_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031))).map Grid.toRows)
private def box10541_1_gram35_run0 : Option (Grid 12) := box10541_1_gram35_run0Rows.map Grid.ofRows
private theorem box10541_1_gram35_run0_eq : (box10541_1_gram33_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031)) = box10541_1_gram35_run0 := by decide +kernel

private theorem box10541_1_gram35_run : box10541_1_gram33_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031) = box10541_1_gram35_run0 :=
  box10541_1_gram35_run0_eq

def box10541_1_gram35 : Tree 12 := .close 13 0x4063604360326340324043104210427660434031743043104031
private theorem box10541_1_gram35_checked : box10541_1_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram35_run (by decide +kernel)

def box10541_1_gram33 : Tree 12 := .split 0 0x0 3 4 (88418218383896) box10541_1_gram34 box10541_1_gram35
private theorem box10541_1_gram33_checked : box10541_1_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram33_run box10541_1_gram33_left_eq box10541_1_gram33_right_eq box10541_1_gram34_checked box10541_1_gram35_checked

def box10541_1_gram1 : Tree 12 := .split 8 0x43804310403143104031438040314380 4 6 (-109603744591010) box10541_1_gram2 box10541_1_gram33
private theorem box10541_1_gram1_checked : box10541_1_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram1_run box10541_1_gram1_left_eq box10541_1_gram1_right_eq box10541_1_gram2_checked box10541_1_gram33_checked

private def box10541_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram0_right.bind (run row10541Orientation.signs 11 0x43104031438043104031438043104031438060734031))).map Grid.toRows)
private def box10541_1_gram36_run0 : Option (Grid 12) := box10541_1_gram36_run0Rows.map Grid.ofRows
private theorem box10541_1_gram36_run0_eq : (box10541_1_gram0_right.bind (run row10541Orientation.signs 11 0x43104031438043104031438043104031438060734031)) = box10541_1_gram36_run0 := by decide +kernel

private theorem box10541_1_gram36_run : box10541_1_gram0_right.bind (run row10541Orientation.signs 11 0x43104031438043104031438043104031438060734031) = box10541_1_gram36_run0 :=
  box10541_1_gram36_run0_eq

private def box10541_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box10541_1_gram36_left : Option (Grid 12) := box10541_1_gram36_leftRows.map Grid.ofRows
private theorem box10541_1_gram36_left_eq : splitChild? row10541Orientation.signs box10541_1_gram36_run0 0 0 4 6 (-109603744591010) false = box10541_1_gram36_left := by decide +kernel

private def box10541_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box10541_1_gram36_right : Option (Grid 12) := box10541_1_gram36_rightRows.map Grid.ofRows
private theorem box10541_1_gram36_right_eq : splitChild? row10541Orientation.signs box10541_1_gram36_run0 0 0 4 6 (-109603744591010) true = box10541_1_gram36_right := by decide +kernel

private theorem box10541_1_gram37_run : box10541_1_gram36_left.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram36_left :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram36_left

private def box10541_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_left 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10541_1_gram37_left : Option (Grid 12) := box10541_1_gram37_leftRows.map Grid.ofRows
private theorem box10541_1_gram37_left_eq : splitChild? row10541Orientation.signs box10541_1_gram36_left 0 0 3 4 (88418218383896) false = box10541_1_gram37_left := by decide +kernel

private def box10541_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_left 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10541_1_gram37_right : Option (Grid 12) := box10541_1_gram37_rightRows.map Grid.ofRows
private theorem box10541_1_gram37_right_eq : splitChild? row10541Orientation.signs box10541_1_gram36_left 0 0 3 4 (88418218383896) true = box10541_1_gram37_right := by decide +kernel

private def box10541_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram37_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031))).map Grid.toRows)
private def box10541_1_gram38_run0 : Option (Grid 12) := box10541_1_gram38_run0Rows.map Grid.ofRows
private theorem box10541_1_gram38_run0_eq : (box10541_1_gram37_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031)) = box10541_1_gram38_run0 := by decide +kernel

private theorem box10541_1_gram38_run : box10541_1_gram37_left.bind (run row10541Orientation.signs 7 0x4031438040314380934190414031) = box10541_1_gram38_run0 :=
  box10541_1_gram38_run0_eq

private def box10541_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram38_run0 0 0 3 6 (157065249771694) false).map Grid.toRows)
private def box10541_1_gram38_left : Option (Grid 12) := box10541_1_gram38_leftRows.map Grid.ofRows
private theorem box10541_1_gram38_left_eq : splitChild? row10541Orientation.signs box10541_1_gram38_run0 0 0 3 6 (157065249771694) false = box10541_1_gram38_left := by decide +kernel

private def box10541_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram38_run0 0 0 3 6 (157065249771694) true).map Grid.toRows)
private def box10541_1_gram38_right : Option (Grid 12) := box10541_1_gram38_rightRows.map Grid.ofRows
private theorem box10541_1_gram38_right_eq : splitChild? row10541Orientation.signs box10541_1_gram38_run0 0 0 3 6 (157065249771694) true = box10541_1_gram38_right := by decide +kernel

private def box10541_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram38_left.bind (run row10541Orientation.signs 2 0x74307063))).map Grid.toRows)
private def box10541_1_gram39_run0 : Option (Grid 12) := box10541_1_gram39_run0Rows.map Grid.ofRows
private theorem box10541_1_gram39_run0_eq : (box10541_1_gram38_left.bind (run row10541Orientation.signs 2 0x74307063)) = box10541_1_gram39_run0 := by decide +kernel

private theorem box10541_1_gram39_run : box10541_1_gram38_left.bind (run row10541Orientation.signs 2 0x74307063) = box10541_1_gram39_run0 :=
  box10541_1_gram39_run0_eq

private def box10541_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram39_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram39_left : Option (Grid 12) := box10541_1_gram39_leftRows.map Grid.ofRows
private theorem box10541_1_gram39_left_eq : splitChild? row10541Orientation.signs box10541_1_gram39_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram39_left := by decide +kernel

private def box10541_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram39_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram39_right : Option (Grid 12) := box10541_1_gram39_rightRows.map Grid.ofRows
private theorem box10541_1_gram39_right_eq : splitChild? row10541Orientation.signs box10541_1_gram39_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram39_right := by decide +kernel

private def box10541_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram39_left.bind (run row10541Orientation.signs 2 0xa964a694))).map Grid.toRows)
private def box10541_1_gram40_run0 : Option (Grid 12) := box10541_1_gram40_run0Rows.map Grid.ofRows
private theorem box10541_1_gram40_run0_eq : (box10541_1_gram39_left.bind (run row10541Orientation.signs 2 0xa964a694)) = box10541_1_gram40_run0 := by decide +kernel

private theorem box10541_1_gram40_run : box10541_1_gram39_left.bind (run row10541Orientation.signs 2 0xa964a694) = box10541_1_gram40_run0 :=
  box10541_1_gram40_run0_eq

private def box10541_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram40_run0 0 0 3 6 (133334497181351) false).map Grid.toRows)
private def box10541_1_gram40_left : Option (Grid 12) := box10541_1_gram40_leftRows.map Grid.ofRows
private theorem box10541_1_gram40_left_eq : splitChild? row10541Orientation.signs box10541_1_gram40_run0 0 0 3 6 (133334497181351) false = box10541_1_gram40_left := by decide +kernel

private def box10541_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram40_run0 0 0 3 6 (133334497181351) true).map Grid.toRows)
private def box10541_1_gram40_right : Option (Grid 12) := box10541_1_gram40_rightRows.map Grid.ofRows
private theorem box10541_1_gram40_right_eq : splitChild? row10541Orientation.signs box10541_1_gram40_run0 0 0 3 6 (133334497181351) true = box10541_1_gram40_right := by decide +kernel

private def box10541_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram40_left.bind (run row10541Orientation.signs 18 0x91309310908493629062927198a021307263906260323240429692712170a07372637063))).map Grid.toRows)
private def box10541_1_gram41_run0 : Option (Grid 12) := box10541_1_gram41_run0Rows.map Grid.ofRows
private theorem box10541_1_gram41_run0_eq : (box10541_1_gram40_left.bind (run row10541Orientation.signs 18 0x91309310908493629062927198a021307263906260323240429692712170a07372637063)) = box10541_1_gram41_run0 := by decide +kernel

private theorem box10541_1_gram41_run : box10541_1_gram40_left.bind (run row10541Orientation.signs 18 0x91309310908493629062927198a021307263906260323240429692712170a07372637063) = box10541_1_gram41_run0 :=
  box10541_1_gram41_run0_eq

def box10541_1_gram41 : Tree 12 := .close 18 0x91309310908493629062927198a021307263906260323240429692712170a07372637063
private theorem box10541_1_gram41_checked : box10541_1_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram41_run (by decide +kernel)

private def box10541_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram40_right.bind (run row10541Orientation.signs 9 0x908498a0906292712170a073607372637063))).map Grid.toRows)
private def box10541_1_gram42_run0 : Option (Grid 12) := box10541_1_gram42_run0Rows.map Grid.ofRows
private theorem box10541_1_gram42_run0_eq : (box10541_1_gram40_right.bind (run row10541Orientation.signs 9 0x908498a0906292712170a073607372637063)) = box10541_1_gram42_run0 := by decide +kernel

private theorem box10541_1_gram42_run : box10541_1_gram40_right.bind (run row10541Orientation.signs 9 0x908498a0906292712170a073607372637063) = box10541_1_gram42_run0 :=
  box10541_1_gram42_run0_eq

def box10541_1_gram42 : Tree 12 := .close 9 0x908498a0906292712170a073607372637063
private theorem box10541_1_gram42_checked : box10541_1_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram42_run (by decide +kernel)

def box10541_1_gram40 : Tree 12 := .split 2 0xa964a694 3 6 (133334497181351) box10541_1_gram41 box10541_1_gram42
private theorem box10541_1_gram40_checked : box10541_1_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram40_run box10541_1_gram40_left_eq box10541_1_gram40_right_eq box10541_1_gram41_checked box10541_1_gram42_checked

private def box10541_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram39_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_1_gram43_run0 : Option (Grid 12) := box10541_1_gram43_run0Rows.map Grid.ofRows
private theorem box10541_1_gram43_run0_eq : (box10541_1_gram39_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_1_gram43_run0 := by decide +kernel

private theorem box10541_1_gram43_run : box10541_1_gram39_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_1_gram43_run0 :=
  box10541_1_gram43_run0_eq

private def box10541_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram43_run0 0 0 3 6 (133334497181351) false).map Grid.toRows)
private def box10541_1_gram43_left : Option (Grid 12) := box10541_1_gram43_leftRows.map Grid.ofRows
private theorem box10541_1_gram43_left_eq : splitChild? row10541Orientation.signs box10541_1_gram43_run0 0 0 3 6 (133334497181351) false = box10541_1_gram43_left := by decide +kernel

private def box10541_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram43_run0 0 0 3 6 (133334497181351) true).map Grid.toRows)
private def box10541_1_gram43_right : Option (Grid 12) := box10541_1_gram43_rightRows.map Grid.ofRows
private theorem box10541_1_gram43_right_eq : splitChild? row10541Orientation.signs box10541_1_gram43_run0 0 0 3 6 (133334497181351) true = box10541_1_gram43_right := by decide +kernel

private def box10541_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram43_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043))).map Grid.toRows)
private def box10541_1_gram44_run0 : Option (Grid 12) := box10541_1_gram44_run0Rows.map Grid.ofRows
private theorem box10541_1_gram44_run0_eq : (box10541_1_gram43_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043)) = box10541_1_gram44_run0 := by decide +kernel

private theorem box10541_1_gram44_run : box10541_1_gram43_left.bind (run row10541Orientation.signs 10 0x9084906298719271976121706130726370636043) = box10541_1_gram44_run0 :=
  box10541_1_gram44_run0_eq

def box10541_1_gram44 : Tree 12 := .close 10 0x9084906298719271976121706130726370636043
private theorem box10541_1_gram44_checked : box10541_1_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram44_run (by decide +kernel)

private def box10541_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram43_right.bind (run row10541Orientation.signs 13 0x9671976161309710976460439062927121707430607372637063))).map Grid.toRows)
private def box10541_1_gram45_run0 : Option (Grid 12) := box10541_1_gram45_run0Rows.map Grid.ofRows
private theorem box10541_1_gram45_run0_eq : (box10541_1_gram43_right.bind (run row10541Orientation.signs 13 0x9671976161309710976460439062927121707430607372637063)) = box10541_1_gram45_run0 := by decide +kernel

private theorem box10541_1_gram45_run : box10541_1_gram43_right.bind (run row10541Orientation.signs 13 0x9671976161309710976460439062927121707430607372637063) = box10541_1_gram45_run0 :=
  box10541_1_gram45_run0_eq

def box10541_1_gram45 : Tree 12 := .close 13 0x9671976161309710976460439062927121707430607372637063
private theorem box10541_1_gram45_checked : box10541_1_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram45_run (by decide +kernel)

def box10541_1_gram43 : Tree 12 := .split 1 0x9764 3 6 (133334497181351) box10541_1_gram44 box10541_1_gram45
private theorem box10541_1_gram43_checked : box10541_1_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram43_run box10541_1_gram43_left_eq box10541_1_gram43_right_eq box10541_1_gram44_checked box10541_1_gram45_checked

def box10541_1_gram39 : Tree 12 := .split 2 0x74307063 4 6 (-157065249771695) box10541_1_gram40 box10541_1_gram43
private theorem box10541_1_gram39_checked : box10541_1_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram39_run box10541_1_gram39_left_eq box10541_1_gram39_right_eq box10541_1_gram40_checked box10541_1_gram43_checked

private def box10541_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram38_right.bind (run row10541Orientation.signs 11 0x70836073726374302130321021303210213032767063))).map Grid.toRows)
private def box10541_1_gram46_run0 : Option (Grid 12) := box10541_1_gram46_run0Rows.map Grid.ofRows
private theorem box10541_1_gram46_run0_eq : (box10541_1_gram38_right.bind (run row10541Orientation.signs 11 0x70836073726374302130321021303210213032767063)) = box10541_1_gram46_run0 := by decide +kernel

private theorem box10541_1_gram46_run : box10541_1_gram38_right.bind (run row10541Orientation.signs 11 0x70836073726374302130321021303210213032767063) = box10541_1_gram46_run0 :=
  box10541_1_gram46_run0_eq

private def box10541_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram46_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram46_left : Option (Grid 12) := box10541_1_gram46_leftRows.map Grid.ofRows
private theorem box10541_1_gram46_left_eq : splitChild? row10541Orientation.signs box10541_1_gram46_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram46_left := by decide +kernel

private def box10541_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram46_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram46_right : Option (Grid 12) := box10541_1_gram46_rightRows.map Grid.ofRows
private theorem box10541_1_gram46_right_eq : splitChild? row10541Orientation.signs box10541_1_gram46_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram46_right := by decide +kernel

private def box10541_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram46_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_1_gram47_run0 : Option (Grid 12) := box10541_1_gram47_run0Rows.map Grid.ofRows
private theorem box10541_1_gram47_run0_eq : (box10541_1_gram46_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_1_gram47_run0 := by decide +kernel

private theorem box10541_1_gram47_run : box10541_1_gram46_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_1_gram47_run0 :=
  box10541_1_gram47_run0_eq

private def box10541_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram47_run0 0 0 3 6 (180796002362036) false).map Grid.toRows)
private def box10541_1_gram47_left : Option (Grid 12) := box10541_1_gram47_leftRows.map Grid.ofRows
private theorem box10541_1_gram47_left_eq : splitChild? row10541Orientation.signs box10541_1_gram47_run0 0 0 3 6 (180796002362036) false = box10541_1_gram47_left := by decide +kernel

private def box10541_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram47_run0 0 0 3 6 (180796002362036) true).map Grid.toRows)
private def box10541_1_gram47_right : Option (Grid 12) := box10541_1_gram47_rightRows.map Grid.ofRows
private theorem box10541_1_gram47_right_eq : splitChild? row10541Orientation.signs box10541_1_gram47_run0 0 0 3 6 (180796002362036) true = box10541_1_gram47_right := by decide +kernel

private def box10541_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram47_left.bind (run row10541Orientation.signs 10 0x2196927692719761972121706130607372637063))).map Grid.toRows)
private def box10541_1_gram48_run0 : Option (Grid 12) := box10541_1_gram48_run0Rows.map Grid.ofRows
private theorem box10541_1_gram48_run0_eq : (box10541_1_gram47_left.bind (run row10541Orientation.signs 10 0x2196927692719761972121706130607372637063)) = box10541_1_gram48_run0 := by decide +kernel

private theorem box10541_1_gram48_run : box10541_1_gram47_left.bind (run row10541Orientation.signs 10 0x2196927692719761972121706130607372637063) = box10541_1_gram48_run0 :=
  box10541_1_gram48_run0_eq

def box10541_1_gram48 : Tree 12 := .close 10 0x2196927692719761972121706130607372637063
private theorem box10541_1_gram48_checked : box10541_1_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram48_run (by decide +kernel)

private def box10541_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram47_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130))).map Grid.toRows)
private def box10541_1_gram49_run0 : Option (Grid 12) := box10541_1_gram49_run0Rows.map Grid.ofRows
private theorem box10541_1_gram49_run0_eq : (box10541_1_gram47_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130)) = box10541_1_gram49_run0 := by decide +kernel

private theorem box10541_1_gram49_run : box10541_1_gram47_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130) = box10541_1_gram49_run0 :=
  box10541_1_gram49_run0_eq

def box10541_1_gram49 : Tree 12 := .close 6 0x321021963276927172616130
private theorem box10541_1_gram49_checked : box10541_1_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram49_run (by decide +kernel)

def box10541_1_gram47 : Tree 12 := .split 1 0x6194 3 6 (180796002362036) box10541_1_gram48 box10541_1_gram49
private theorem box10541_1_gram47_checked : box10541_1_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram46_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram47_run box10541_1_gram47_left_eq box10541_1_gram47_right_eq box10541_1_gram48_checked box10541_1_gram49_checked

private def box10541_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram46_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_1_gram50_run0 : Option (Grid 12) := box10541_1_gram50_run0Rows.map Grid.ofRows
private theorem box10541_1_gram50_run0_eq : (box10541_1_gram46_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_1_gram50_run0 := by decide +kernel

private theorem box10541_1_gram50_run : box10541_1_gram46_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_1_gram50_run0 :=
  box10541_1_gram50_run0_eq

private def box10541_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram50_run0 0 0 3 6 (180796002362036) false).map Grid.toRows)
private def box10541_1_gram50_left : Option (Grid 12) := box10541_1_gram50_leftRows.map Grid.ofRows
private theorem box10541_1_gram50_left_eq : splitChild? row10541Orientation.signs box10541_1_gram50_run0 0 0 3 6 (180796002362036) false = box10541_1_gram50_left := by decide +kernel

private def box10541_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram50_run0 0 0 3 6 (180796002362036) true).map Grid.toRows)
private def box10541_1_gram50_right : Option (Grid 12) := box10541_1_gram50_rightRows.map Grid.ofRows
private theorem box10541_1_gram50_right_eq : splitChild? row10541Orientation.signs box10541_1_gram50_run0 0 0 3 6 (180796002362036) true = box10541_1_gram50_right := by decide +kernel

private def box10541_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram50_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063))).map Grid.toRows)
private def box10541_1_gram51_run0 : Option (Grid 12) := box10541_1_gram51_run0Rows.map Grid.ofRows
private theorem box10541_1_gram51_run0_eq : (box10541_1_gram50_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063)) = box10541_1_gram51_run0 := by decide +kernel

private theorem box10541_1_gram51_run : box10541_1_gram50_left.bind (run row10541Orientation.signs 8 0x96719761972121706130607372637063) = box10541_1_gram51_run0 :=
  box10541_1_gram51_run0_eq

def box10541_1_gram51 : Tree 12 := .close 8 0x96719761972121706130607372637063
private theorem box10541_1_gram51_checked : box10541_1_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram51_run (by decide +kernel)

private def box10541_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram50_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073))).map Grid.toRows)
private def box10541_1_gram52_run0 : Option (Grid 12) := box10541_1_gram52_run0Rows.map Grid.ofRows
private theorem box10541_1_gram52_run0_eq : (box10541_1_gram50_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073)) = box10541_1_gram52_run0 := by decide +kernel

private theorem box10541_1_gram52_run : box10541_1_gram50_right.bind (run row10541Orientation.signs 7 0x9761972172606130213032766073) = box10541_1_gram52_run0 :=
  box10541_1_gram52_run0_eq

def box10541_1_gram52 : Tree 12 := .close 7 0x9761972172606130213032766073
private theorem box10541_1_gram52_checked : box10541_1_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram52_run (by decide +kernel)

def box10541_1_gram50 : Tree 12 := .split 1 0x9764 3 6 (180796002362036) box10541_1_gram51 box10541_1_gram52
private theorem box10541_1_gram50_checked : box10541_1_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram50_run box10541_1_gram50_left_eq box10541_1_gram50_right_eq box10541_1_gram51_checked box10541_1_gram52_checked

def box10541_1_gram46 : Tree 12 := .split 11 0x70836073726374302130321021303210213032767063 4 6 (-157065249771695) box10541_1_gram47 box10541_1_gram50
private theorem box10541_1_gram46_checked : box10541_1_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram46_run box10541_1_gram46_left_eq box10541_1_gram46_right_eq box10541_1_gram47_checked box10541_1_gram50_checked

def box10541_1_gram38 : Tree 12 := .split 7 0x4031438040314380934190414031 3 6 (157065249771694) box10541_1_gram39 box10541_1_gram46
private theorem box10541_1_gram38_checked : box10541_1_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram38_run box10541_1_gram38_left_eq box10541_1_gram38_right_eq box10541_1_gram39_checked box10541_1_gram46_checked

private def box10541_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram37_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031))).map Grid.toRows)
private def box10541_1_gram53_run0 : Option (Grid 12) := box10541_1_gram53_run0Rows.map Grid.ofRows
private theorem box10541_1_gram53_run0_eq : (box10541_1_gram37_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031)) = box10541_1_gram53_run0 := by decide +kernel

private theorem box10541_1_gram53_run : box10541_1_gram37_right.bind (run row10541Orientation.signs 7 0x7083804340314310403143104031) = box10541_1_gram53_run0 :=
  box10541_1_gram53_run0_eq

private def box10541_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram53_run0 0 0 3 6 (157065249771694) false).map Grid.toRows)
private def box10541_1_gram53_left : Option (Grid 12) := box10541_1_gram53_leftRows.map Grid.ofRows
private theorem box10541_1_gram53_left_eq : splitChild? row10541Orientation.signs box10541_1_gram53_run0 0 0 3 6 (157065249771694) false = box10541_1_gram53_left := by decide +kernel

private def box10541_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram53_run0 0 0 3 6 (157065249771694) true).map Grid.toRows)
private def box10541_1_gram53_right : Option (Grid 12) := box10541_1_gram53_rightRows.map Grid.ofRows
private theorem box10541_1_gram53_right_eq : splitChild? row10541Orientation.signs box10541_1_gram53_run0 0 0 3 6 (157065249771694) true = box10541_1_gram53_right := by decide +kernel

private def box10541_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram53_left.bind (run row10541Orientation.signs 9 0x613090414031743043106073726370638143))).map Grid.toRows)
private def box10541_1_gram54_run0 : Option (Grid 12) := box10541_1_gram54_run0Rows.map Grid.ofRows
private theorem box10541_1_gram54_run0_eq : (box10541_1_gram53_left.bind (run row10541Orientation.signs 9 0x613090414031743043106073726370638143)) = box10541_1_gram54_run0 := by decide +kernel

private theorem box10541_1_gram54_run : box10541_1_gram53_left.bind (run row10541Orientation.signs 9 0x613090414031743043106073726370638143) = box10541_1_gram54_run0 :=
  box10541_1_gram54_run0_eq

private def box10541_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram54_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box10541_1_gram54_left : Option (Grid 12) := box10541_1_gram54_leftRows.map Grid.ofRows
private theorem box10541_1_gram54_left_eq : splitChild? row10541Orientation.signs box10541_1_gram54_run0 0 0 4 6 (-157065249771695) false = box10541_1_gram54_left := by decide +kernel

private def box10541_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram54_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box10541_1_gram54_right : Option (Grid 12) := box10541_1_gram54_rightRows.map Grid.ofRows
private theorem box10541_1_gram54_right_eq : splitChild? row10541Orientation.signs box10541_1_gram54_run0 0 0 4 6 (-157065249771695) true = box10541_1_gram54_right := by decide +kernel

private def box10541_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram54_left.bind (run row10541Orientation.signs 6 0x97647430749698a4a964a643))).map Grid.toRows)
private def box10541_1_gram55_run0 : Option (Grid 12) := box10541_1_gram55_run0Rows.map Grid.ofRows
private theorem box10541_1_gram55_run0_eq : (box10541_1_gram54_left.bind (run row10541Orientation.signs 6 0x97647430749698a4a964a643)) = box10541_1_gram55_run0 := by decide +kernel

private theorem box10541_1_gram55_run : box10541_1_gram54_left.bind (run row10541Orientation.signs 6 0x97647430749698a4a964a643) = box10541_1_gram55_run0 :=
  box10541_1_gram55_run0_eq

private def box10541_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram55_run0 0 0 3 6 (133334497181351) false).map Grid.toRows)
private def box10541_1_gram55_left : Option (Grid 12) := box10541_1_gram55_leftRows.map Grid.ofRows
private theorem box10541_1_gram55_left_eq : splitChild? row10541Orientation.signs box10541_1_gram55_run0 0 0 3 6 (133334497181351) false = box10541_1_gram55_left := by decide +kernel

private def box10541_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram55_run0 0 0 3 6 (133334497181351) true).map Grid.toRows)
private def box10541_1_gram55_right : Option (Grid 12) := box10541_1_gram55_rightRows.map Grid.ofRows
private theorem box10541_1_gram55_right_eq : splitChild? row10541Orientation.signs box10541_1_gram55_run0 0 0 3 6 (133334497181351) true = box10541_1_gram55_right := by decide +kernel

private def box10541_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram55_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063))).map Grid.toRows)
private def box10541_1_gram56_run0 : Option (Grid 12) := box10541_1_gram56_run0Rows.map Grid.ofRows
private theorem box10541_1_gram56_run0_eq : (box10541_1_gram55_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063)) = box10541_1_gram56_run0 := by decide +kernel

private theorem box10541_1_gram56_run : box10541_1_gram55_left.bind (run row10541Orientation.signs 6 0x809490629271217072637063) = box10541_1_gram56_run0 :=
  box10541_1_gram56_run0_eq

def box10541_1_gram56 : Tree 12 := .close 6 0x809490629271217072637063
private theorem box10541_1_gram56_checked : box10541_1_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram56_run (by decide +kernel)

private def box10541_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram55_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063))).map Grid.toRows)
private def box10541_1_gram57_run0 : Option (Grid 12) := box10541_1_gram57_run0Rows.map Grid.ofRows
private theorem box10541_1_gram57_run0_eq : (box10541_1_gram55_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063)) = box10541_1_gram57_run0 := by decide +kernel

private theorem box10541_1_gram57_run : box10541_1_gram55_right.bind (run row10541Orientation.signs 6 0x809490629271217072637063) = box10541_1_gram57_run0 :=
  box10541_1_gram57_run0_eq

def box10541_1_gram57 : Tree 12 := .close 6 0x809490629271217072637063
private theorem box10541_1_gram57_checked : box10541_1_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram57_run (by decide +kernel)

def box10541_1_gram55 : Tree 12 := .split 6 0x97647430749698a4a964a643 3 6 (133334497181351) box10541_1_gram56 box10541_1_gram57
private theorem box10541_1_gram55_checked : box10541_1_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram55_run box10541_1_gram55_left_eq box10541_1_gram55_right_eq box10541_1_gram56_checked box10541_1_gram57_checked

private def box10541_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram54_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140))).map Grid.toRows)
private def box10541_1_gram58_run0 : Option (Grid 12) := box10541_1_gram58_run0Rows.map Grid.ofRows
private theorem box10541_1_gram58_run0_eq : (box10541_1_gram54_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140)) = box10541_1_gram58_run0 := by decide +kernel

private theorem box10541_1_gram58_run : box10541_1_gram54_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140) = box10541_1_gram58_run0 :=
  box10541_1_gram58_run0_eq

def box10541_1_gram58 : Tree 12 := .close 7 0x9084906298719271976197646140
private theorem box10541_1_gram58_checked : box10541_1_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram54_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram58_run (by decide +kernel)

def box10541_1_gram54 : Tree 12 := .split 9 0x613090414031743043106073726370638143 4 6 (-157065249771695) box10541_1_gram55 box10541_1_gram58
private theorem box10541_1_gram54_checked : box10541_1_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram54_run box10541_1_gram54_left_eq box10541_1_gram54_right_eq box10541_1_gram55_checked box10541_1_gram58_checked

private def box10541_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram53_right.bind (run row10541Orientation.signs 10 0x4320429692717261217072606130327660737063))).map Grid.toRows)
private def box10541_1_gram59_run0 : Option (Grid 12) := box10541_1_gram59_run0Rows.map Grid.ofRows
private theorem box10541_1_gram59_run0_eq : (box10541_1_gram53_right.bind (run row10541Orientation.signs 10 0x4320429692717261217072606130327660737063)) = box10541_1_gram59_run0 := by decide +kernel

private theorem box10541_1_gram59_run : box10541_1_gram53_right.bind (run row10541Orientation.signs 10 0x4320429692717261217072606130327660737063) = box10541_1_gram59_run0 :=
  box10541_1_gram59_run0_eq

def box10541_1_gram59 : Tree 12 := .close 10 0x4320429692717261217072606130327660737063
private theorem box10541_1_gram59_checked : box10541_1_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram59_run (by decide +kernel)

def box10541_1_gram53 : Tree 12 := .split 7 0x7083804340314310403143104031 3 6 (157065249771694) box10541_1_gram54 box10541_1_gram59
private theorem box10541_1_gram53_checked : box10541_1_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram53_run box10541_1_gram53_left_eq box10541_1_gram53_right_eq box10541_1_gram54_checked box10541_1_gram59_checked

def box10541_1_gram37 : Tree 12 := .split 0 0x0 3 4 (88418218383896) box10541_1_gram38 box10541_1_gram53
private theorem box10541_1_gram37_checked : box10541_1_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram37_run box10541_1_gram37_left_eq box10541_1_gram37_right_eq box10541_1_gram38_checked box10541_1_gram53_checked

private theorem box10541_1_gram60_run : box10541_1_gram36_right.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram36_right :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram36_right

private def box10541_1_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_right 0 0 3 4 (88418218383896) false).map Grid.toRows)
private def box10541_1_gram60_left : Option (Grid 12) := box10541_1_gram60_leftRows.map Grid.ofRows
private theorem box10541_1_gram60_left_eq : splitChild? row10541Orientation.signs box10541_1_gram36_right 0 0 3 4 (88418218383896) false = box10541_1_gram60_left := by decide +kernel

private def box10541_1_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram36_right 0 0 3 4 (88418218383896) true).map Grid.toRows)
private def box10541_1_gram60_right : Option (Grid 12) := box10541_1_gram60_rightRows.map Grid.ofRows
private theorem box10541_1_gram60_right_eq : splitChild? row10541Orientation.signs box10541_1_gram36_right 0 0 3 4 (88418218383896) true = box10541_1_gram60_right := by decide +kernel

private def box10541_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram60_left.bind (run row10541Orientation.signs 5 0x40314380403143804031))).map Grid.toRows)
private def box10541_1_gram61_run0 : Option (Grid 12) := box10541_1_gram61_run0Rows.map Grid.ofRows
private theorem box10541_1_gram61_run0_eq : (box10541_1_gram60_left.bind (run row10541Orientation.signs 5 0x40314380403143804031)) = box10541_1_gram61_run0 := by decide +kernel

private theorem box10541_1_gram61_run : box10541_1_gram60_left.bind (run row10541Orientation.signs 5 0x40314380403143804031) = box10541_1_gram61_run0 :=
  box10541_1_gram61_run0_eq

private def box10541_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram61_run0 0 0 3 6 (157065249771694) false).map Grid.toRows)
private def box10541_1_gram61_left : Option (Grid 12) := box10541_1_gram61_leftRows.map Grid.ofRows
private theorem box10541_1_gram61_left_eq : splitChild? row10541Orientation.signs box10541_1_gram61_run0 0 0 3 6 (157065249771694) false = box10541_1_gram61_left := by decide +kernel

private def box10541_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram61_run0 0 0 3 6 (157065249771694) true).map Grid.toRows)
private def box10541_1_gram61_right : Option (Grid 12) := box10541_1_gram61_rightRows.map Grid.ofRows
private theorem box10541_1_gram61_right_eq : splitChild? row10541Orientation.signs box10541_1_gram61_run0 0 0 3 6 (157065249771694) true = box10541_1_gram61_right := by decide +kernel

private def box10541_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram61_left.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_1_gram62_run0 : Option (Grid 12) := box10541_1_gram62_run0Rows.map Grid.ofRows
private theorem box10541_1_gram62_run0_eq : (box10541_1_gram61_left.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_1_gram62_run0 := by decide +kernel

private theorem box10541_1_gram62_run : box10541_1_gram61_left.bind (run row10541Orientation.signs 2 0x64306043) = box10541_1_gram62_run0 :=
  box10541_1_gram62_run0_eq

def box10541_1_gram62 : Tree 12 := .close 2 0x64306043
private theorem box10541_1_gram62_checked : box10541_1_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram61_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram62_run (by decide +kernel)

private def box10541_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram61_right.bind (run row10541Orientation.signs 5 0x32107083607321303276))).map Grid.toRows)
private def box10541_1_gram63_run0 : Option (Grid 12) := box10541_1_gram63_run0Rows.map Grid.ofRows
private theorem box10541_1_gram63_run0_eq : (box10541_1_gram61_right.bind (run row10541Orientation.signs 5 0x32107083607321303276)) = box10541_1_gram63_run0 := by decide +kernel

private theorem box10541_1_gram63_run : box10541_1_gram61_right.bind (run row10541Orientation.signs 5 0x32107083607321303276) = box10541_1_gram63_run0 :=
  box10541_1_gram63_run0_eq

private def box10541_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram63_run0 0 0 4 6 (-68273737286661) false).map Grid.toRows)
private def box10541_1_gram63_left : Option (Grid 12) := box10541_1_gram63_leftRows.map Grid.ofRows
private theorem box10541_1_gram63_left_eq : splitChild? row10541Orientation.signs box10541_1_gram63_run0 0 0 4 6 (-68273737286661) false = box10541_1_gram63_left := by decide +kernel

private def box10541_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram63_run0 0 0 4 6 (-68273737286661) true).map Grid.toRows)
private def box10541_1_gram63_right : Option (Grid 12) := box10541_1_gram63_rightRows.map Grid.ofRows
private theorem box10541_1_gram63_right_eq : splitChild? row10541Orientation.signs box10541_1_gram63_run0 0 0 4 6 (-68273737286661) true = box10541_1_gram63_right := by decide +kernel

private theorem box10541_1_gram64_run : box10541_1_gram63_left.bind (run row10541Orientation.signs 0 0x0) = box10541_1_gram63_left :=
  run_from_zero row10541Orientation.signs 0 box10541_1_gram63_left

private def box10541_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram63_left 0 0 3 6 (180796002362036) false).map Grid.toRows)
private def box10541_1_gram64_left : Option (Grid 12) := box10541_1_gram64_leftRows.map Grid.ofRows
private theorem box10541_1_gram64_left_eq : splitChild? row10541Orientation.signs box10541_1_gram63_left 0 0 3 6 (180796002362036) false = box10541_1_gram64_left := by decide +kernel

private def box10541_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_1_gram63_left 0 0 3 6 (180796002362036) true).map Grid.toRows)
private def box10541_1_gram64_right : Option (Grid 12) := box10541_1_gram64_rightRows.map Grid.ofRows
private theorem box10541_1_gram64_right_eq : splitChild? row10541Orientation.signs box10541_1_gram63_left 0 0 3 6 (180796002362036) true = box10541_1_gram64_right := by decide +kernel

private def box10541_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram64_left.bind (run row10541Orientation.signs 4 0x6430431040636043))).map Grid.toRows)
private def box10541_1_gram65_run0 : Option (Grid 12) := box10541_1_gram65_run0Rows.map Grid.ofRows
private theorem box10541_1_gram65_run0_eq : (box10541_1_gram64_left.bind (run row10541Orientation.signs 4 0x6430431040636043)) = box10541_1_gram65_run0 := by decide +kernel

private theorem box10541_1_gram65_run : box10541_1_gram64_left.bind (run row10541Orientation.signs 4 0x6430431040636043) = box10541_1_gram65_run0 :=
  box10541_1_gram65_run0_eq

def box10541_1_gram65 : Tree 12 := .close 4 0x6430431040636043
private theorem box10541_1_gram65_checked : box10541_1_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram64_left = true :=
  Tree.checkToFrom_close_eq box10541_1_gram65_run (by decide +kernel)

private def box10541_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram64_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073))).map Grid.toRows)
private def box10541_1_gram66_run0 : Option (Grid 12) := box10541_1_gram66_run0Rows.map Grid.ofRows
private theorem box10541_1_gram66_run0_eq : (box10541_1_gram64_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073)) = box10541_1_gram66_run0 := by decide +kernel

private theorem box10541_1_gram66_run : box10541_1_gram64_right.bind (run row10541Orientation.signs 7 0x9271926172616130213032766073) = box10541_1_gram66_run0 :=
  box10541_1_gram66_run0_eq

def box10541_1_gram66 : Tree 12 := .close 7 0x9271926172616130213032766073
private theorem box10541_1_gram66_checked : box10541_1_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram66_run (by decide +kernel)

def box10541_1_gram64 : Tree 12 := .split 0 0x0 3 6 (180796002362036) box10541_1_gram65 box10541_1_gram66
private theorem box10541_1_gram64_checked : box10541_1_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram64_run box10541_1_gram64_left_eq box10541_1_gram64_right_eq box10541_1_gram65_checked box10541_1_gram66_checked

private def box10541_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram63_right.bind (run row10541Orientation.signs 2 0x64306043))).map Grid.toRows)
private def box10541_1_gram67_run0 : Option (Grid 12) := box10541_1_gram67_run0Rows.map Grid.ofRows
private theorem box10541_1_gram67_run0_eq : (box10541_1_gram63_right.bind (run row10541Orientation.signs 2 0x64306043)) = box10541_1_gram67_run0 := by decide +kernel

private theorem box10541_1_gram67_run : box10541_1_gram63_right.bind (run row10541Orientation.signs 2 0x64306043) = box10541_1_gram67_run0 :=
  box10541_1_gram67_run0_eq

def box10541_1_gram67 : Tree 12 := .close 2 0x64306043
private theorem box10541_1_gram67_checked : box10541_1_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram63_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram67_run (by decide +kernel)

def box10541_1_gram63 : Tree 12 := .split 5 0x32107083607321303276 4 6 (-68273737286661) box10541_1_gram64 box10541_1_gram67
private theorem box10541_1_gram63_checked : box10541_1_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram63_run box10541_1_gram63_left_eq box10541_1_gram63_right_eq box10541_1_gram64_checked box10541_1_gram67_checked

def box10541_1_gram61 : Tree 12 := .split 5 0x40314380403143804031 3 6 (157065249771694) box10541_1_gram62 box10541_1_gram63
private theorem box10541_1_gram61_checked : box10541_1_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram60_left = true :=
  Tree.checkToFrom_split_eq box10541_1_gram61_run box10541_1_gram61_left_eq box10541_1_gram61_right_eq box10541_1_gram62_checked box10541_1_gram63_checked

private def box10541_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram60_right.bind (run row10541Orientation.signs 32 0x90629271976161402130642072a84296976490646073824342314031634032407430213064204310427670836073804374a2904182314231403132408230213043107083814380434231403132404310421042764031743043104031))).map Grid.toRows)
private def box10541_1_gram68_run0 : Option (Grid 12) := box10541_1_gram68_run0Rows.map Grid.ofRows
private theorem box10541_1_gram68_run0_eq : (box10541_1_gram60_right.bind (run row10541Orientation.signs 32 0x90629271976161402130642072a84296976490646073824342314031634032407430213064204310427670836073804374a2904182314231403132408230213043107083814380434231403132404310421042764031743043104031)) = box10541_1_gram68_run0 := by decide +kernel

private def box10541_1_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_1_gram68_run0.bind (run row10541Orientation.signs 14 0x90629271976161402130642072a84296976490646073824342314031))).map Grid.toRows)
private def box10541_1_gram68_run32 : Option (Grid 12) := box10541_1_gram68_run32Rows.map Grid.ofRows
private theorem box10541_1_gram68_run32_eq : (box10541_1_gram68_run0.bind (run row10541Orientation.signs 14 0x90629271976161402130642072a84296976490646073824342314031)) = box10541_1_gram68_run32 := by decide +kernel

private theorem box10541_1_gram68_run : box10541_1_gram60_right.bind (run row10541Orientation.signs 46 0x90629271976161402130642072a84296976490646073824342314031634032407430213064204310427670836073804374a2904182314231403132408230213043107083814380434231403132404310421042764031743043104031) = box10541_1_gram68_run32 :=
  run_from_eq row10541Orientation.signs 32 14 0x90629271976161402130642072a84296976490646073824342314031634032407430213064204310427670836073804374a2904182314231403132408230213043107083814380434231403132404310421042764031743043104031 box10541_1_gram68_run0_eq (box10541_1_gram68_run32_eq)

def box10541_1_gram68 : Tree 12 := .close 46 0x90629271976161402130642072a84296976490646073824342314031634032407430213064204310427670836073804374a2904182314231403132408230213043107083814380434231403132404310421042764031743043104031
private theorem box10541_1_gram68_checked : box10541_1_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram60_right = true :=
  Tree.checkToFrom_close_eq box10541_1_gram68_run (by decide +kernel)

def box10541_1_gram60 : Tree 12 := .split 0 0x0 3 4 (88418218383896) box10541_1_gram61 box10541_1_gram68
private theorem box10541_1_gram60_checked : box10541_1_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram60_run box10541_1_gram60_left_eq box10541_1_gram60_right_eq box10541_1_gram61_checked box10541_1_gram68_checked

def box10541_1_gram36 : Tree 12 := .split 11 0x43104031438043104031438043104031438060734031 4 6 (-109603744591010) box10541_1_gram37 box10541_1_gram60
private theorem box10541_1_gram36_checked : box10541_1_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_1_gram36_run box10541_1_gram36_left_eq box10541_1_gram36_right_eq box10541_1_gram37_checked box10541_1_gram60_checked

def box10541_1_gram0 : Tree 12 := .split 10 0x321087a3708321303210a38787a3a08321303210 3 6 (109603744591009) box10541_1_gram1 box10541_1_gram36
private theorem box10541_1_gram0_checked : box10541_1_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_1_start = true :=
  Tree.checkToFrom_split_eq box10541_1_gram0_run box10541_1_gram0_left_eq box10541_1_gram0_right_eq box10541_1_gram1_checked box10541_1_gram36_checked

def box10541_1 : CoherenceTree 12 := .box box10541_1_gram0

theorem box10541_1_checked : box10541_1.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10541_1_gram0)
    box10541_1_start_eq box10541_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

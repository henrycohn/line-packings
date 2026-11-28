module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10541_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10541_3_start : Option (Grid 12) := box10541_3_startRows.map Grid.ofRows
private theorem box10541_3_start_eq : (some (angleStart row10541Pattern row10541Cuts (204896190859312, 205265626766245))) = box10541_3_start := by decide +kernel

private def box10541_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_start.bind (run row10541Orientation.signs 13 0x321070832130321087a321303210a38787a321303210a0832130))).map Grid.toRows)
private def box10541_3_gram0_run0 : Option (Grid 12) := box10541_3_gram0_run0Rows.map Grid.ofRows
private theorem box10541_3_gram0_run0_eq : (box10541_3_start.bind (run row10541Orientation.signs 13 0x321070832130321087a321303210a38787a321303210a0832130)) = box10541_3_gram0_run0 := by decide +kernel

private theorem box10541_3_gram0_run : box10541_3_start.bind (run row10541Orientation.signs 13 0x321070832130321087a321303210a38787a321303210a0832130) = box10541_3_gram0_run0 :=
  box10541_3_gram0_run0_eq

private def box10541_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram0_run0 0 0 3 6 (111046945961443) false).map Grid.toRows)
private def box10541_3_gram0_left : Option (Grid 12) := box10541_3_gram0_leftRows.map Grid.ofRows
private theorem box10541_3_gram0_left_eq : splitChild? row10541Orientation.signs box10541_3_gram0_run0 0 0 3 6 (111046945961443) false = box10541_3_gram0_left := by decide +kernel

private def box10541_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram0_run0 0 0 3 6 (111046945961443) true).map Grid.toRows)
private def box10541_3_gram0_right : Option (Grid 12) := box10541_3_gram0_rightRows.map Grid.ofRows
private theorem box10541_3_gram0_right_eq : splitChild? row10541Orientation.signs box10541_3_gram0_run0 0 0 3 6 (111046945961443) true = box10541_3_gram0_right := by decide +kernel

private def box10541_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram0_left.bind (run row10541Orientation.signs 10 0x4310403143104031438043104031438040314380))).map Grid.toRows)
private def box10541_3_gram1_run0 : Option (Grid 12) := box10541_3_gram1_run0Rows.map Grid.ofRows
private theorem box10541_3_gram1_run0_eq : (box10541_3_gram0_left.bind (run row10541Orientation.signs 10 0x4310403143104031438043104031438040314380)) = box10541_3_gram1_run0 := by decide +kernel

private theorem box10541_3_gram1_run : box10541_3_gram0_left.bind (run row10541Orientation.signs 10 0x4310403143104031438043104031438040314380) = box10541_3_gram1_run0 :=
  box10541_3_gram1_run0_eq

private def box10541_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram1_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box10541_3_gram1_left : Option (Grid 12) := box10541_3_gram1_leftRows.map Grid.ofRows
private theorem box10541_3_gram1_left_eq : splitChild? row10541Orientation.signs box10541_3_gram1_run0 0 0 4 6 (-111046945961444) false = box10541_3_gram1_left := by decide +kernel

private def box10541_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram1_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box10541_3_gram1_right : Option (Grid 12) := box10541_3_gram1_rightRows.map Grid.ofRows
private theorem box10541_3_gram1_right_eq : splitChild? row10541Orientation.signs box10541_3_gram1_run0 0 0 4 6 (-111046945961444) true = box10541_3_gram1_right := by decide +kernel

private theorem box10541_3_gram2_run : box10541_3_gram1_left.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram1_left :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram1_left

private def box10541_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram1_left 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10541_3_gram2_left : Option (Grid 12) := box10541_3_gram2_leftRows.map Grid.ofRows
private theorem box10541_3_gram2_left_eq : splitChild? row10541Orientation.signs box10541_3_gram1_left 0 0 3 4 (90148770763226) false = box10541_3_gram2_left := by decide +kernel

private def box10541_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram1_left 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10541_3_gram2_right : Option (Grid 12) := box10541_3_gram2_rightRows.map Grid.ofRows
private theorem box10541_3_gram2_right_eq : splitChild? row10541Orientation.signs box10541_3_gram1_left 0 0 3 4 (90148770763226) true = box10541_3_gram2_right := by decide +kernel

private def box10541_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram2_left.bind (run row10541Orientation.signs 11 0x74304031438040314380403143808143934190414031))).map Grid.toRows)
private def box10541_3_gram3_run0 : Option (Grid 12) := box10541_3_gram3_run0Rows.map Grid.ofRows
private theorem box10541_3_gram3_run0_eq : (box10541_3_gram2_left.bind (run row10541Orientation.signs 11 0x74304031438040314380403143808143934190414031)) = box10541_3_gram3_run0 := by decide +kernel

private theorem box10541_3_gram3_run : box10541_3_gram2_left.bind (run row10541Orientation.signs 11 0x74304031438040314380403143808143934190414031) = box10541_3_gram3_run0 :=
  box10541_3_gram3_run0_eq

private def box10541_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram3_run0 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box10541_3_gram3_left : Option (Grid 12) := box10541_3_gram3_leftRows.map Grid.ofRows
private theorem box10541_3_gram3_left_eq : splitChild? row10541Orientation.signs box10541_3_gram3_run0 0 0 3 6 (63937605559042) false = box10541_3_gram3_left := by decide +kernel

private def box10541_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram3_run0 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box10541_3_gram3_right : Option (Grid 12) := box10541_3_gram3_rightRows.map Grid.ofRows
private theorem box10541_3_gram3_right_eq : splitChild? row10541Orientation.signs box10541_3_gram3_run0 0 0 3 6 (63937605559042) true = box10541_3_gram3_right := by decide +kernel

private def box10541_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram3_left.bind (run row10541Orientation.signs 2 0x61736032))).map Grid.toRows)
private def box10541_3_gram4_run0 : Option (Grid 12) := box10541_3_gram4_run0Rows.map Grid.ofRows
private theorem box10541_3_gram4_run0_eq : (box10541_3_gram3_left.bind (run row10541Orientation.signs 2 0x61736032)) = box10541_3_gram4_run0 := by decide +kernel

private theorem box10541_3_gram4_run : box10541_3_gram3_left.bind (run row10541Orientation.signs 2 0x61736032) = box10541_3_gram4_run0 :=
  box10541_3_gram4_run0_eq

private def box10541_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram4_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram4_left : Option (Grid 12) := box10541_3_gram4_leftRows.map Grid.ofRows
private theorem box10541_3_gram4_left_eq : splitChild? row10541Orientation.signs box10541_3_gram4_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram4_left := by decide +kernel

private def box10541_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram4_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram4_right : Option (Grid 12) := box10541_3_gram4_rightRows.map Grid.ofRows
private theorem box10541_3_gram4_right_eq : splitChild? row10541Orientation.signs box10541_3_gram4_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram4_right := by decide +kernel

private def box10541_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694))).map Grid.toRows)
private def box10541_3_gram5_run0 : Option (Grid 12) := box10541_3_gram5_run0Rows.map Grid.ofRows
private theorem box10541_3_gram5_run0_eq : (box10541_3_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694)) = box10541_3_gram5_run0 := by decide +kernel

private theorem box10541_3_gram5_run : box10541_3_gram4_left.bind (run row10541Orientation.signs 4 0x869498a4a964a694) = box10541_3_gram5_run0 :=
  box10541_3_gram5_run0_eq

private def box10541_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram5_run0 0 0 3 6 (40382935357842) false).map Grid.toRows)
private def box10541_3_gram5_left : Option (Grid 12) := box10541_3_gram5_leftRows.map Grid.ofRows
private theorem box10541_3_gram5_left_eq : splitChild? row10541Orientation.signs box10541_3_gram5_run0 0 0 3 6 (40382935357842) false = box10541_3_gram5_left := by decide +kernel

private def box10541_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram5_run0 0 0 3 6 (40382935357842) true).map Grid.toRows)
private def box10541_3_gram5_right : Option (Grid 12) := box10541_3_gram5_rightRows.map Grid.ofRows
private theorem box10541_3_gram5_right_eq : splitChild? row10541Orientation.signs box10541_3_gram5_run0 0 0 3 6 (40382935357842) true = box10541_3_gram5_right := by decide +kernel

private def box10541_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram5_left.bind (run row10541Orientation.signs 20 0x63416431613043969376976461836043864160314031743061304396937661838673706360436032))).map Grid.toRows)
private def box10541_3_gram6_run0 : Option (Grid 12) := box10541_3_gram6_run0Rows.map Grid.ofRows
private theorem box10541_3_gram6_run0_eq : (box10541_3_gram5_left.bind (run row10541Orientation.signs 20 0x63416431613043969376976461836043864160314031743061304396937661838673706360436032)) = box10541_3_gram6_run0 := by decide +kernel

private theorem box10541_3_gram6_run : box10541_3_gram5_left.bind (run row10541Orientation.signs 20 0x63416431613043969376976461836043864160314031743061304396937661838673706360436032) = box10541_3_gram6_run0 :=
  box10541_3_gram6_run0_eq

def box10541_3_gram6 : Tree 12 := .close 20 0x63416431613043969376976461836043864160314031743061304396937661838673706360436032
private theorem box10541_3_gram6_checked : box10541_3_gram6.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram6_run (by decide +kernel)

private def box10541_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043))).map Grid.toRows)
private def box10541_3_gram7_run0 : Option (Grid 12) := box10541_3_gram7_run0Rows.map Grid.ofRows
private theorem box10541_3_gram7_run0_eq : (box10541_3_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043)) = box10541_3_gram7_run0 := by decide +kernel

private theorem box10541_3_gram7_run : box10541_3_gram5_right.bind (run row10541Orientation.signs 5 0x74306183867370636043) = box10541_3_gram7_run0 :=
  box10541_3_gram7_run0_eq

private def box10541_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram7_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box10541_3_gram7_left : Option (Grid 12) := box10541_3_gram7_leftRows.map Grid.ofRows
private theorem box10541_3_gram7_left_eq : splitChild? row10541Orientation.signs box10541_3_gram7_run0 0 0 4 6 (-181710956565045) false = box10541_3_gram7_left := by decide +kernel

private def box10541_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram7_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box10541_3_gram7_right : Option (Grid 12) := box10541_3_gram7_rightRows.map Grid.ofRows
private theorem box10541_3_gram7_right_eq : splitChild? row10541Orientation.signs box10541_3_gram7_run0 0 0 4 6 (-181710956565045) true = box10541_3_gram7_right := by decide +kernel

private def box10541_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram7_left.bind (run row10541Orientation.signs 9 0x936464939361937661a4a694a194a9649764))).map Grid.toRows)
private def box10541_3_gram8_run0 : Option (Grid 12) := box10541_3_gram8_run0Rows.map Grid.ofRows
private theorem box10541_3_gram8_run0_eq : (box10541_3_gram7_left.bind (run row10541Orientation.signs 9 0x936464939361937661a4a694a194a9649764)) = box10541_3_gram8_run0 := by decide +kernel

private theorem box10541_3_gram8_run : box10541_3_gram7_left.bind (run row10541Orientation.signs 9 0x936464939361937661a4a694a194a9649764) = box10541_3_gram8_run0 :=
  box10541_3_gram8_run0_eq

def box10541_3_gram8 : Tree 12 := .close 9 0x936464939361937661a4a694a194a9649764
private theorem box10541_3_gram8_checked : box10541_3_gram8.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram8_run (by decide +kernel)

private def box10541_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364))).map Grid.toRows)
private def box10541_3_gram9_run0 : Option (Grid 12) := box10541_3_gram9_run0Rows.map Grid.ofRows
private theorem box10541_3_gram9_run0_eq : (box10541_3_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364)) = box10541_3_gram9_run0 := by decide +kernel

private theorem box10541_3_gram9_run : box10541_3_gram7_right.bind (run row10541Orientation.signs 3 0x937697649364) = box10541_3_gram9_run0 :=
  box10541_3_gram9_run0_eq

def box10541_3_gram9 : Tree 12 := .close 3 0x937697649364
private theorem box10541_3_gram9_checked : box10541_3_gram9.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram9_run (by decide +kernel)

def box10541_3_gram7 : Tree 12 := .split 5 0x74306183867370636043 4 6 (-181710956565045) box10541_3_gram8 box10541_3_gram9
private theorem box10541_3_gram7_checked : box10541_3_gram7.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram7_run box10541_3_gram7_left_eq box10541_3_gram7_right_eq box10541_3_gram8_checked box10541_3_gram9_checked

def box10541_3_gram5 : Tree 12 := .split 4 0x869498a4a964a694 3 6 (40382935357842) box10541_3_gram6 box10541_3_gram7
private theorem box10541_3_gram5_checked : box10541_3_gram5.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram5_run box10541_3_gram5_left_eq box10541_3_gram5_right_eq box10541_3_gram6_checked box10541_3_gram7_checked

private def box10541_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram4_right.bind (run row10541Orientation.signs 25 0x9263924393629341923142314321213042103210214021304263324042104263213093764276976472633260743070636043))).map Grid.toRows)
private def box10541_3_gram10_run0 : Option (Grid 12) := box10541_3_gram10_run0Rows.map Grid.ofRows
private theorem box10541_3_gram10_run0_eq : (box10541_3_gram4_right.bind (run row10541Orientation.signs 25 0x9263924393629341923142314321213042103210214021304263324042104263213093764276976472633260743070636043)) = box10541_3_gram10_run0 := by decide +kernel

private theorem box10541_3_gram10_run : box10541_3_gram4_right.bind (run row10541Orientation.signs 25 0x9263924393629341923142314321213042103210214021304263324042104263213093764276976472633260743070636043) = box10541_3_gram10_run0 :=
  box10541_3_gram10_run0_eq

def box10541_3_gram10 : Tree 12 := .close 25 0x9263924393629341923142314321213042103210214021304263324042104263213093764276976472633260743070636043
private theorem box10541_3_gram10_checked : box10541_3_gram10.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram10_run (by decide +kernel)

def box10541_3_gram4 : Tree 12 := .split 2 0x61736032 4 6 (-158156286363845) box10541_3_gram5 box10541_3_gram10
private theorem box10541_3_gram4_checked : box10541_3_gram4.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram4_run box10541_3_gram4_left_eq box10541_3_gram4_right_eq box10541_3_gram5_checked box10541_3_gram10_checked

private theorem box10541_3_gram11_run : box10541_3_gram3_right.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram3_right :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram3_right

private def box10541_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram3_right 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram11_left : Option (Grid 12) := box10541_3_gram11_leftRows.map Grid.ofRows
private theorem box10541_3_gram11_left_eq : splitChild? row10541Orientation.signs box10541_3_gram3_right 0 0 4 6 (-158156286363845) false = box10541_3_gram11_left := by decide +kernel

private def box10541_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram3_right 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram11_right : Option (Grid 12) := box10541_3_gram11_rightRows.map Grid.ofRows
private theorem box10541_3_gram11_right_eq : splitChild? row10541Orientation.signs box10541_3_gram3_right 0 0 4 6 (-158156286363845) true = box10541_3_gram11_right := by decide +kernel

private def box10541_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram11_left.bind (run row10541Orientation.signs 4 0x98a4a9647496a694))).map Grid.toRows)
private def box10541_3_gram12_run0 : Option (Grid 12) := box10541_3_gram12_run0Rows.map Grid.ofRows
private theorem box10541_3_gram12_run0_eq : (box10541_3_gram11_left.bind (run row10541Orientation.signs 4 0x98a4a9647496a694)) = box10541_3_gram12_run0 := by decide +kernel

private theorem box10541_3_gram12_run : box10541_3_gram11_left.bind (run row10541Orientation.signs 4 0x98a4a9647496a694) = box10541_3_gram12_run0 :=
  box10541_3_gram12_run0_eq

private def box10541_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram12_run0 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box10541_3_gram12_left : Option (Grid 12) := box10541_3_gram12_leftRows.map Grid.ofRows
private theorem box10541_3_gram12_left_eq : splitChild? row10541Orientation.signs box10541_3_gram12_run0 0 0 3 6 (87492275760242) false = box10541_3_gram12_left := by decide +kernel

private def box10541_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram12_run0 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box10541_3_gram12_right : Option (Grid 12) := box10541_3_gram12_rightRows.map Grid.ofRows
private theorem box10541_3_gram12_right_eq : splitChild? row10541Orientation.signs box10541_3_gram12_run0 0 0 3 6 (87492275760242) true = box10541_3_gram12_right := by decide +kernel

private def box10541_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram12_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_3_gram13_run0 : Option (Grid 12) := box10541_3_gram13_run0Rows.map Grid.ofRows
private theorem box10541_3_gram13_run0_eq : (box10541_3_gram12_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_3_gram13_run0 := by decide +kernel

private theorem box10541_3_gram13_run : box10541_3_gram12_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_3_gram13_run0 :=
  box10541_3_gram13_run0_eq

private def box10541_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram13_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box10541_3_gram13_left : Option (Grid 12) := box10541_3_gram13_leftRows.map Grid.ofRows
private theorem box10541_3_gram13_left_eq : splitChild? row10541Orientation.signs box10541_3_gram13_run0 0 0 4 6 (-181710956565045) false = box10541_3_gram13_left := by decide +kernel

private def box10541_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram13_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box10541_3_gram13_right : Option (Grid 12) := box10541_3_gram13_rightRows.map Grid.ofRows
private theorem box10541_3_gram13_right_eq : splitChild? row10541Orientation.signs box10541_3_gram13_run0 0 0 4 6 (-181710956565045) true = box10541_3_gram13_right := by decide +kernel

private def box10541_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram13_left.bind (run row10541Orientation.signs 16 0x321032962196937692719761726161a4a194a964976461837496a69486946194))).map Grid.toRows)
private def box10541_3_gram14_run0 : Option (Grid 12) := box10541_3_gram14_run0Rows.map Grid.ofRows
private theorem box10541_3_gram14_run0_eq : (box10541_3_gram13_left.bind (run row10541Orientation.signs 16 0x321032962196937692719761726161a4a194a964976461837496a69486946194)) = box10541_3_gram14_run0 := by decide +kernel

private theorem box10541_3_gram14_run : box10541_3_gram13_left.bind (run row10541Orientation.signs 16 0x321032962196937692719761726161a4a194a964976461837496a69486946194) = box10541_3_gram14_run0 :=
  box10541_3_gram14_run0_eq

def box10541_3_gram14 : Tree 12 := .close 16 0x321032962196937692719761726161a4a194a964976461837496a69486946194
private theorem box10541_3_gram14_checked : box10541_3_gram14.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram14_run (by decide +kernel)

private def box10541_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043))).map Grid.toRows)
private def box10541_3_gram15_run0 : Option (Grid 12) := box10541_3_gram15_run0Rows.map Grid.ofRows
private theorem box10541_3_gram15_run0_eq : (box10541_3_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043)) = box10541_3_gram15_run0 := by decide +kernel

private theorem box10541_3_gram15_run : box10541_3_gram13_right.bind (run row10541Orientation.signs 12 0x639493649362927197613260613061a4a194a96497646043) = box10541_3_gram15_run0 :=
  box10541_3_gram15_run0_eq

def box10541_3_gram15 : Tree 12 := .close 12 0x639493649362927197613260613061a4a194a96497646043
private theorem box10541_3_gram15_checked : box10541_3_gram15.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram15_run (by decide +kernel)

def box10541_3_gram13 : Tree 12 := .split 2 0x86737263 4 6 (-181710956565045) box10541_3_gram14 box10541_3_gram15
private theorem box10541_3_gram13_checked : box10541_3_gram13.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram13_run box10541_3_gram13_left_eq box10541_3_gram13_right_eq box10541_3_gram14_checked box10541_3_gram15_checked

private def box10541_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram12_right.bind (run row10541Orientation.signs 1 0x7263))).map Grid.toRows)
private def box10541_3_gram16_run0 : Option (Grid 12) := box10541_3_gram16_run0Rows.map Grid.ofRows
private theorem box10541_3_gram16_run0_eq : (box10541_3_gram12_right.bind (run row10541Orientation.signs 1 0x7263)) = box10541_3_gram16_run0 := by decide +kernel

private theorem box10541_3_gram16_run : box10541_3_gram12_right.bind (run row10541Orientation.signs 1 0x7263) = box10541_3_gram16_run0 :=
  box10541_3_gram16_run0_eq

private def box10541_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram16_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box10541_3_gram16_left : Option (Grid 12) := box10541_3_gram16_leftRows.map Grid.ofRows
private theorem box10541_3_gram16_left_eq : splitChild? row10541Orientation.signs box10541_3_gram16_run0 0 0 4 6 (-181710956565045) false = box10541_3_gram16_left := by decide +kernel

private def box10541_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram16_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box10541_3_gram16_right : Option (Grid 12) := box10541_3_gram16_rightRows.map Grid.ofRows
private theorem box10541_3_gram16_right_eq : splitChild? row10541Orientation.signs box10541_3_gram16_run0 0 0 4 6 (-181710956565045) true = box10541_3_gram16_right := by decide +kernel

private def box10541_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram16_left.bind (run row10541Orientation.signs 19 0x9062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194))).map Grid.toRows)
private def box10541_3_gram17_run0 : Option (Grid 12) := box10541_3_gram17_run0Rows.map Grid.ofRows
private theorem box10541_3_gram17_run0_eq : (box10541_3_gram16_left.bind (run row10541Orientation.signs 19 0x9062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194)) = box10541_3_gram17_run0 := by decide +kernel

private theorem box10541_3_gram17_run : box10541_3_gram16_left.bind (run row10541Orientation.signs 19 0x9062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194) = box10541_3_gram17_run0 :=
  box10541_3_gram17_run0_eq

def box10541_3_gram17 : Tree 12 := .close 19 0x9062603292713240213032104296219690849271976198a461a4a194a96497647496a6946194
private theorem box10541_3_gram17_checked : box10541_3_gram17.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram17_run (by decide +kernel)

private def box10541_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram16_right.bind (run row10541Orientation.signs 11 0x90629231903121309364936260323240429692719764))).map Grid.toRows)
private def box10541_3_gram18_run0 : Option (Grid 12) := box10541_3_gram18_run0Rows.map Grid.ofRows
private theorem box10541_3_gram18_run0_eq : (box10541_3_gram16_right.bind (run row10541Orientation.signs 11 0x90629231903121309364936260323240429692719764)) = box10541_3_gram18_run0 := by decide +kernel

private theorem box10541_3_gram18_run : box10541_3_gram16_right.bind (run row10541Orientation.signs 11 0x90629231903121309364936260323240429692719764) = box10541_3_gram18_run0 :=
  box10541_3_gram18_run0_eq

def box10541_3_gram18 : Tree 12 := .close 11 0x90629231903121309364936260323240429692719764
private theorem box10541_3_gram18_checked : box10541_3_gram18.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram18_run (by decide +kernel)

def box10541_3_gram16 : Tree 12 := .split 1 0x7263 4 6 (-181710956565045) box10541_3_gram17 box10541_3_gram18
private theorem box10541_3_gram16_checked : box10541_3_gram16.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram16_run box10541_3_gram16_left_eq box10541_3_gram16_right_eq box10541_3_gram17_checked box10541_3_gram18_checked

def box10541_3_gram12 : Tree 12 := .split 4 0x98a4a9647496a694 3 6 (87492275760242) box10541_3_gram13 box10541_3_gram16
private theorem box10541_3_gram12_checked : box10541_3_gram12.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram12_run box10541_3_gram12_left_eq box10541_3_gram12_right_eq box10541_3_gram13_checked box10541_3_gram16_checked

private theorem box10541_3_gram19_run : box10541_3_gram11_right.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram11_right :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram11_right

private def box10541_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram11_right 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box10541_3_gram19_left : Option (Grid 12) := box10541_3_gram19_leftRows.map Grid.ofRows
private theorem box10541_3_gram19_left_eq : splitChild? row10541Orientation.signs box10541_3_gram11_right 0 0 3 6 (87492275760242) false = box10541_3_gram19_left := by decide +kernel

private def box10541_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram11_right 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box10541_3_gram19_right : Option (Grid 12) := box10541_3_gram19_rightRows.map Grid.ofRows
private theorem box10541_3_gram19_right_eq : splitChild? row10541Orientation.signs box10541_3_gram11_right 0 0 3 6 (87492275760242) true = box10541_3_gram19_right := by decide +kernel

private def box10541_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram19_left.bind (run row10541Orientation.signs 7 0x6493936292712130726332606043))).map Grid.toRows)
private def box10541_3_gram20_run0 : Option (Grid 12) := box10541_3_gram20_run0Rows.map Grid.ofRows
private theorem box10541_3_gram20_run0_eq : (box10541_3_gram19_left.bind (run row10541Orientation.signs 7 0x6493936292712130726332606043)) = box10541_3_gram20_run0 := by decide +kernel

private theorem box10541_3_gram20_run : box10541_3_gram19_left.bind (run row10541Orientation.signs 7 0x6493936292712130726332606043) = box10541_3_gram20_run0 :=
  box10541_3_gram20_run0_eq

def box10541_3_gram20 : Tree 12 := .close 7 0x6493936292712130726332606043
private theorem box10541_3_gram20_checked : box10541_3_gram20.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram20_run (by decide +kernel)

private def box10541_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram19_right.bind (run row10541Orientation.signs 13 0x9310908493629062987192719761613060439764607374637263))).map Grid.toRows)
private def box10541_3_gram21_run0 : Option (Grid 12) := box10541_3_gram21_run0Rows.map Grid.ofRows
private theorem box10541_3_gram21_run0_eq : (box10541_3_gram19_right.bind (run row10541Orientation.signs 13 0x9310908493629062987192719761613060439764607374637263)) = box10541_3_gram21_run0 := by decide +kernel

private theorem box10541_3_gram21_run : box10541_3_gram19_right.bind (run row10541Orientation.signs 13 0x9310908493629062987192719761613060439764607374637263) = box10541_3_gram21_run0 :=
  box10541_3_gram21_run0_eq

def box10541_3_gram21 : Tree 12 := .close 13 0x9310908493629062987192719761613060439764607374637263
private theorem box10541_3_gram21_checked : box10541_3_gram21.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram21_run (by decide +kernel)

def box10541_3_gram19 : Tree 12 := .split 0 0x0 3 6 (87492275760242) box10541_3_gram20 box10541_3_gram21
private theorem box10541_3_gram19_checked : box10541_3_gram19.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram19_run box10541_3_gram19_left_eq box10541_3_gram19_right_eq box10541_3_gram20_checked box10541_3_gram21_checked

def box10541_3_gram11 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box10541_3_gram12 box10541_3_gram19
private theorem box10541_3_gram11_checked : box10541_3_gram11.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram11_run box10541_3_gram11_left_eq box10541_3_gram11_right_eq box10541_3_gram12_checked box10541_3_gram19_checked

def box10541_3_gram3 : Tree 12 := .split 11 0x74304031438040314380403143808143934190414031 3 6 (63937605559042) box10541_3_gram4 box10541_3_gram11
private theorem box10541_3_gram3_checked : box10541_3_gram3.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram3_run box10541_3_gram3_left_eq box10541_3_gram3_right_eq box10541_3_gram4_checked box10541_3_gram11_checked

private def box10541_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031))).map Grid.toRows)
private def box10541_3_gram22_run0 : Option (Grid 12) := box10541_3_gram22_run0Rows.map Grid.ofRows
private theorem box10541_3_gram22_run0_eq : (box10541_3_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031)) = box10541_3_gram22_run0 := by decide +kernel

private theorem box10541_3_gram22_run : box10541_3_gram2_right.bind (run row10541Orientation.signs 7 0x4031431040314310403143104031) = box10541_3_gram22_run0 :=
  box10541_3_gram22_run0_eq

private def box10541_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram22_run0 0 0 3 6 (63937605559042) false).map Grid.toRows)
private def box10541_3_gram22_left : Option (Grid 12) := box10541_3_gram22_leftRows.map Grid.ofRows
private theorem box10541_3_gram22_left_eq : splitChild? row10541Orientation.signs box10541_3_gram22_run0 0 0 3 6 (63937605559042) false = box10541_3_gram22_left := by decide +kernel

private def box10541_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram22_run0 0 0 3 6 (63937605559042) true).map Grid.toRows)
private def box10541_3_gram22_right : Option (Grid 12) := box10541_3_gram22_rightRows.map Grid.ofRows
private theorem box10541_3_gram22_right_eq : splitChild? row10541Orientation.signs box10541_3_gram22_run0 0 0 3 6 (63937605559042) true = box10541_3_gram22_right := by decide +kernel

private def box10541_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram22_left.bind (run row10541Orientation.signs 21 0x603232606032326060436032934140313260743043107063814360324031326043106043603240314310))).map Grid.toRows)
private def box10541_3_gram23_run0 : Option (Grid 12) := box10541_3_gram23_run0Rows.map Grid.ofRows
private theorem box10541_3_gram23_run0_eq : (box10541_3_gram22_left.bind (run row10541Orientation.signs 21 0x603232606032326060436032934140313260743043107063814360324031326043106043603240314310)) = box10541_3_gram23_run0 := by decide +kernel

private theorem box10541_3_gram23_run : box10541_3_gram22_left.bind (run row10541Orientation.signs 21 0x603232606032326060436032934140313260743043107063814360324031326043106043603240314310) = box10541_3_gram23_run0 :=
  box10541_3_gram23_run0_eq

private def box10541_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram23_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram23_left : Option (Grid 12) := box10541_3_gram23_leftRows.map Grid.ofRows
private theorem box10541_3_gram23_left_eq : splitChild? row10541Orientation.signs box10541_3_gram23_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram23_left := by decide +kernel

private def box10541_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram23_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram23_right : Option (Grid 12) := box10541_3_gram23_rightRows.map Grid.ofRows
private theorem box10541_3_gram23_right_eq : splitChild? row10541Orientation.signs box10541_3_gram23_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram23_right := by decide +kernel

private def box10541_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram23_left.bind (run row10541Orientation.signs 11 0x90849062603292719761983132606140937697646043))).map Grid.toRows)
private def box10541_3_gram24_run0 : Option (Grid 12) := box10541_3_gram24_run0Rows.map Grid.ofRows
private theorem box10541_3_gram24_run0_eq : (box10541_3_gram23_left.bind (run row10541Orientation.signs 11 0x90849062603292719761983132606140937697646043)) = box10541_3_gram24_run0 := by decide +kernel

private theorem box10541_3_gram24_run : box10541_3_gram23_left.bind (run row10541Orientation.signs 11 0x90849062603292719761983132606140937697646043) = box10541_3_gram24_run0 :=
  box10541_3_gram24_run0_eq

def box10541_3_gram24 : Tree 12 := .close 11 0x90849062603292719761983132606140937697646043
private theorem box10541_3_gram24_checked : box10541_3_gram24.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram24_run (by decide +kernel)

private def box10541_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram23_right.bind (run row10541Orientation.signs 4 0x4063603232606340))).map Grid.toRows)
private def box10541_3_gram25_run0 : Option (Grid 12) := box10541_3_gram25_run0Rows.map Grid.ofRows
private theorem box10541_3_gram25_run0_eq : (box10541_3_gram23_right.bind (run row10541Orientation.signs 4 0x4063603232606340)) = box10541_3_gram25_run0 := by decide +kernel

private theorem box10541_3_gram25_run : box10541_3_gram23_right.bind (run row10541Orientation.signs 4 0x4063603232606340) = box10541_3_gram25_run0 :=
  box10541_3_gram25_run0_eq

def box10541_3_gram25 : Tree 12 := .close 4 0x4063603232606340
private theorem box10541_3_gram25_checked : box10541_3_gram25.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram25_run (by decide +kernel)

def box10541_3_gram23 : Tree 12 := .split 21 0x603232606032326060436032934140313260743043107063814360324031326043106043603240314310 4 6 (-158156286363845) box10541_3_gram24 box10541_3_gram25
private theorem box10541_3_gram23_checked : box10541_3_gram23.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram23_run box10541_3_gram23_left_eq box10541_3_gram23_right_eq box10541_3_gram24_checked box10541_3_gram25_checked

private def box10541_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram22_right.bind (run row10541Orientation.signs 9 0x6073431070838143a0438043904140314310))).map Grid.toRows)
private def box10541_3_gram26_run0 : Option (Grid 12) := box10541_3_gram26_run0Rows.map Grid.ofRows
private theorem box10541_3_gram26_run0_eq : (box10541_3_gram22_right.bind (run row10541Orientation.signs 9 0x6073431070838143a0438043904140314310)) = box10541_3_gram26_run0 := by decide +kernel

private theorem box10541_3_gram26_run : box10541_3_gram22_right.bind (run row10541Orientation.signs 9 0x6073431070838143a0438043904140314310) = box10541_3_gram26_run0 :=
  box10541_3_gram26_run0_eq

private def box10541_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram26_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram26_left : Option (Grid 12) := box10541_3_gram26_leftRows.map Grid.ofRows
private theorem box10541_3_gram26_left_eq : splitChild? row10541Orientation.signs box10541_3_gram26_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram26_left := by decide +kernel

private def box10541_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram26_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram26_right : Option (Grid 12) := box10541_3_gram26_rightRows.map Grid.ofRows
private theorem box10541_3_gram26_right_eq : splitChild? row10541Orientation.signs box10541_3_gram26_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram26_right := by decide +kernel

private def box10541_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram26_left.bind (run row10541Orientation.signs 6 0x7430938498a4a9647496a694))).map Grid.toRows)
private def box10541_3_gram27_run0 : Option (Grid 12) := box10541_3_gram27_run0Rows.map Grid.ofRows
private theorem box10541_3_gram27_run0_eq : (box10541_3_gram26_left.bind (run row10541Orientation.signs 6 0x7430938498a4a9647496a694)) = box10541_3_gram27_run0 := by decide +kernel

private theorem box10541_3_gram27_run : box10541_3_gram26_left.bind (run row10541Orientation.signs 6 0x7430938498a4a9647496a694) = box10541_3_gram27_run0 :=
  box10541_3_gram27_run0_eq

private def box10541_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram27_run0 0 0 3 6 (87492275760242) false).map Grid.toRows)
private def box10541_3_gram27_left : Option (Grid 12) := box10541_3_gram27_leftRows.map Grid.ofRows
private theorem box10541_3_gram27_left_eq : splitChild? row10541Orientation.signs box10541_3_gram27_run0 0 0 3 6 (87492275760242) false = box10541_3_gram27_left := by decide +kernel

private def box10541_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram27_run0 0 0 3 6 (87492275760242) true).map Grid.toRows)
private def box10541_3_gram27_right : Option (Grid 12) := box10541_3_gram27_rightRows.map Grid.ofRows
private theorem box10541_3_gram27_right_eq : splitChild? row10541Orientation.signs box10541_3_gram27_run0 0 0 3 6 (87492275760242) true = box10541_3_gram27_right := by decide +kernel

private def box10541_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram27_left.bind (run row10541Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box10541_3_gram28_run0 : Option (Grid 12) := box10541_3_gram28_run0Rows.map Grid.ofRows
private theorem box10541_3_gram28_run0_eq : (box10541_3_gram27_left.bind (run row10541Orientation.signs 2 0x86737263)) = box10541_3_gram28_run0 := by decide +kernel

private theorem box10541_3_gram28_run : box10541_3_gram27_left.bind (run row10541Orientation.signs 2 0x86737263) = box10541_3_gram28_run0 :=
  box10541_3_gram28_run0_eq

private def box10541_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram28_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box10541_3_gram28_left : Option (Grid 12) := box10541_3_gram28_leftRows.map Grid.ofRows
private theorem box10541_3_gram28_left_eq : splitChild? row10541Orientation.signs box10541_3_gram28_run0 0 0 4 6 (-181710956565045) false = box10541_3_gram28_left := by decide +kernel

private def box10541_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram28_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box10541_3_gram28_right : Option (Grid 12) := box10541_3_gram28_rightRows.map Grid.ofRows
private theorem box10541_3_gram28_right_eq : splitChild? row10541Orientation.signs box10541_3_gram28_run0 0 0 4 6 (-181710956565045) true = box10541_3_gram28_right := by decide +kernel

private def box10541_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram28_left.bind (run row10541Orientation.signs 15 0x9084906298719271976160a861a4a6948694a194a094a9649764a6436143))).map Grid.toRows)
private def box10541_3_gram29_run0 : Option (Grid 12) := box10541_3_gram29_run0Rows.map Grid.ofRows
private theorem box10541_3_gram29_run0_eq : (box10541_3_gram28_left.bind (run row10541Orientation.signs 15 0x9084906298719271976160a861a4a6948694a194a094a9649764a6436143)) = box10541_3_gram29_run0 := by decide +kernel

private theorem box10541_3_gram29_run : box10541_3_gram28_left.bind (run row10541Orientation.signs 15 0x9084906298719271976160a861a4a6948694a194a094a9649764a6436143) = box10541_3_gram29_run0 :=
  box10541_3_gram29_run0_eq

def box10541_3_gram29 : Tree 12 := .close 15 0x9084906298719271976160a861a4a6948694a194a094a9649764a6436143
private theorem box10541_3_gram29_checked : box10541_3_gram29.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram29_run (by decide +kernel)

private def box10541_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463))).map Grid.toRows)
private def box10541_3_gram30_run0 : Option (Grid 12) := box10541_3_gram30_run0Rows.map Grid.ofRows
private theorem box10541_3_gram30_run0_eq : (box10541_3_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463)) = box10541_3_gram30_run0 := by decide +kernel

private theorem box10541_3_gram30_run : box10541_3_gram28_right.bind (run row10541Orientation.signs 4 0x9376976493647463) = box10541_3_gram30_run0 :=
  box10541_3_gram30_run0_eq

def box10541_3_gram30 : Tree 12 := .close 4 0x9376976493647463
private theorem box10541_3_gram30_checked : box10541_3_gram30.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram30_run (by decide +kernel)

def box10541_3_gram28 : Tree 12 := .split 2 0x86737263 4 6 (-181710956565045) box10541_3_gram29 box10541_3_gram30
private theorem box10541_3_gram28_checked : box10541_3_gram28.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram28_run box10541_3_gram28_left_eq box10541_3_gram28_right_eq box10541_3_gram29_checked box10541_3_gram30_checked

private def box10541_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram27_right.bind (run row10541Orientation.signs 2 0x60737263))).map Grid.toRows)
private def box10541_3_gram31_run0 : Option (Grid 12) := box10541_3_gram31_run0Rows.map Grid.ofRows
private theorem box10541_3_gram31_run0_eq : (box10541_3_gram27_right.bind (run row10541Orientation.signs 2 0x60737263)) = box10541_3_gram31_run0 := by decide +kernel

private theorem box10541_3_gram31_run : box10541_3_gram27_right.bind (run row10541Orientation.signs 2 0x60737263) = box10541_3_gram31_run0 :=
  box10541_3_gram31_run0_eq

private def box10541_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram31_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box10541_3_gram31_left : Option (Grid 12) := box10541_3_gram31_leftRows.map Grid.ofRows
private theorem box10541_3_gram31_left_eq : splitChild? row10541Orientation.signs box10541_3_gram31_run0 0 0 4 6 (-181710956565045) false = box10541_3_gram31_left := by decide +kernel

private def box10541_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram31_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box10541_3_gram31_right : Option (Grid 12) := box10541_3_gram31_rightRows.map Grid.ofRows
private theorem box10541_3_gram31_right_eq : splitChild? row10541Orientation.signs box10541_3_gram31_run0 0 0 4 6 (-181710956565045) true = box10541_3_gram31_right := by decide +kernel

private def box10541_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram31_left.bind (run row10541Orientation.signs 10 0x9084906298719271976161a4a194a9649764a643))).map Grid.toRows)
private def box10541_3_gram32_run0 : Option (Grid 12) := box10541_3_gram32_run0Rows.map Grid.ofRows
private theorem box10541_3_gram32_run0_eq : (box10541_3_gram31_left.bind (run row10541Orientation.signs 10 0x9084906298719271976161a4a194a9649764a643)) = box10541_3_gram32_run0 := by decide +kernel

private theorem box10541_3_gram32_run : box10541_3_gram31_left.bind (run row10541Orientation.signs 10 0x9084906298719271976161a4a194a9649764a643) = box10541_3_gram32_run0 :=
  box10541_3_gram32_run0_eq

def box10541_3_gram32 : Tree 12 := .close 10 0x9084906298719271976161a4a194a9649764a643
private theorem box10541_3_gram32_checked : box10541_3_gram32.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram32_run (by decide +kernel)

private def box10541_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061406043))).map Grid.toRows)
private def box10541_3_gram33_run0 : Option (Grid 12) := box10541_3_gram33_run0Rows.map Grid.ofRows
private theorem box10541_3_gram33_run0_eq : (box10541_3_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061406043)) = box10541_3_gram33_run0 := by decide +kernel

private theorem box10541_3_gram33_run : box10541_3_gram31_right.bind (run row10541Orientation.signs 8 0x90439362906292719761326061406043) = box10541_3_gram33_run0 :=
  box10541_3_gram33_run0_eq

def box10541_3_gram33 : Tree 12 := .close 8 0x90439362906292719761326061406043
private theorem box10541_3_gram33_checked : box10541_3_gram33.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram33_run (by decide +kernel)

def box10541_3_gram31 : Tree 12 := .split 2 0x60737263 4 6 (-181710956565045) box10541_3_gram32 box10541_3_gram33
private theorem box10541_3_gram31_checked : box10541_3_gram31.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram31_run box10541_3_gram31_left_eq box10541_3_gram31_right_eq box10541_3_gram32_checked box10541_3_gram33_checked

def box10541_3_gram27 : Tree 12 := .split 6 0x7430938498a4a9647496a694 3 6 (87492275760242) box10541_3_gram28 box10541_3_gram31
private theorem box10541_3_gram27_checked : box10541_3_gram27.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram27_run box10541_3_gram27_left_eq box10541_3_gram27_right_eq box10541_3_gram28_checked box10541_3_gram31_checked

private def box10541_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram26_right.bind (run row10541Orientation.signs 6 0x604360323260634064306043))).map Grid.toRows)
private def box10541_3_gram34_run0 : Option (Grid 12) := box10541_3_gram34_run0Rows.map Grid.ofRows
private theorem box10541_3_gram34_run0_eq : (box10541_3_gram26_right.bind (run row10541Orientation.signs 6 0x604360323260634064306043)) = box10541_3_gram34_run0 := by decide +kernel

private theorem box10541_3_gram34_run : box10541_3_gram26_right.bind (run row10541Orientation.signs 6 0x604360323260634064306043) = box10541_3_gram34_run0 :=
  box10541_3_gram34_run0_eq

def box10541_3_gram34 : Tree 12 := .close 6 0x604360323260634064306043
private theorem box10541_3_gram34_checked : box10541_3_gram34.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram34_run (by decide +kernel)

def box10541_3_gram26 : Tree 12 := .split 9 0x6073431070838143a0438043904140314310 4 6 (-158156286363845) box10541_3_gram27 box10541_3_gram34
private theorem box10541_3_gram26_checked : box10541_3_gram26.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram26_run box10541_3_gram26_left_eq box10541_3_gram26_right_eq box10541_3_gram27_checked box10541_3_gram34_checked

def box10541_3_gram22 : Tree 12 := .split 7 0x4031431040314310403143104031 3 6 (63937605559042) box10541_3_gram23 box10541_3_gram26
private theorem box10541_3_gram22_checked : box10541_3_gram22.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram22_run box10541_3_gram22_left_eq box10541_3_gram22_right_eq box10541_3_gram23_checked box10541_3_gram26_checked

def box10541_3_gram2 : Tree 12 := .split 0 0x0 3 4 (90148770763226) box10541_3_gram3 box10541_3_gram22
private theorem box10541_3_gram2_checked : box10541_3_gram2.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram2_run box10541_3_gram2_left_eq box10541_3_gram2_right_eq box10541_3_gram3_checked box10541_3_gram22_checked

private def box10541_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram1_right.bind (run row10541Orientation.signs 1 0x8694))).map Grid.toRows)
private def box10541_3_gram35_run0 : Option (Grid 12) := box10541_3_gram35_run0Rows.map Grid.ofRows
private theorem box10541_3_gram35_run0_eq : (box10541_3_gram1_right.bind (run row10541Orientation.signs 1 0x8694)) = box10541_3_gram35_run0 := by decide +kernel

private theorem box10541_3_gram35_run : box10541_3_gram1_right.bind (run row10541Orientation.signs 1 0x8694) = box10541_3_gram35_run0 :=
  box10541_3_gram35_run0_eq

private def box10541_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram35_run0 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10541_3_gram35_left : Option (Grid 12) := box10541_3_gram35_leftRows.map Grid.ofRows
private theorem box10541_3_gram35_left_eq : splitChild? row10541Orientation.signs box10541_3_gram35_run0 0 0 3 4 (90148770763226) false = box10541_3_gram35_left := by decide +kernel

private def box10541_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram35_run0 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10541_3_gram35_right : Option (Grid 12) := box10541_3_gram35_rightRows.map Grid.ofRows
private theorem box10541_3_gram35_right_eq : splitChild? row10541Orientation.signs box10541_3_gram35_run0 0 0 3 4 (90148770763226) true = box10541_3_gram35_right := by decide +kernel

private def box10541_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram35_left.bind (run row10541Orientation.signs 10 0x6173604363404031438040314380814360434031))).map Grid.toRows)
private def box10541_3_gram36_run0 : Option (Grid 12) := box10541_3_gram36_run0Rows.map Grid.ofRows
private theorem box10541_3_gram36_run0_eq : (box10541_3_gram35_left.bind (run row10541Orientation.signs 10 0x6173604363404031438040314380814360434031)) = box10541_3_gram36_run0 := by decide +kernel

private theorem box10541_3_gram36_run : box10541_3_gram35_left.bind (run row10541Orientation.signs 10 0x6173604363404031438040314380814360434031) = box10541_3_gram36_run0 :=
  box10541_3_gram36_run0_eq

private def box10541_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram36_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box10541_3_gram36_left : Option (Grid 12) := box10541_3_gram36_leftRows.map Grid.ofRows
private theorem box10541_3_gram36_left_eq : splitChild? row10541Orientation.signs box10541_3_gram36_run0 0 0 4 6 (-63937605559043) false = box10541_3_gram36_left := by decide +kernel

private def box10541_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram36_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box10541_3_gram36_right : Option (Grid 12) := box10541_3_gram36_rightRows.map Grid.ofRows
private theorem box10541_3_gram36_right_eq : splitChild? row10541Orientation.signs box10541_3_gram36_run0 0 0 4 6 (-63937605559043) true = box10541_3_gram36_right := by decide +kernel

private def box10541_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140))).map Grid.toRows)
private def box10541_3_gram37_run0 : Option (Grid 12) := box10541_3_gram37_run0Rows.map Grid.ofRows
private theorem box10541_3_gram37_run0_eq : (box10541_3_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140)) = box10541_3_gram37_run0 := by decide +kernel

private theorem box10541_3_gram37_run : box10541_3_gram36_left.bind (run row10541Orientation.signs 8 0x86949871976186418631618486736140) = box10541_3_gram37_run0 :=
  box10541_3_gram37_run0_eq

def box10541_3_gram37 : Tree 12 := .close 8 0x86949871976186418631618486736140
private theorem box10541_3_gram37_checked : box10541_3_gram37.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram37_run (by decide +kernel)

private def box10541_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram36_right.bind (run row10541Orientation.signs 6 0x406360324361326063406140))).map Grid.toRows)
private def box10541_3_gram38_run0 : Option (Grid 12) := box10541_3_gram38_run0Rows.map Grid.ofRows
private theorem box10541_3_gram38_run0_eq : (box10541_3_gram36_right.bind (run row10541Orientation.signs 6 0x406360324361326063406140)) = box10541_3_gram38_run0 := by decide +kernel

private theorem box10541_3_gram38_run : box10541_3_gram36_right.bind (run row10541Orientation.signs 6 0x406360324361326063406140) = box10541_3_gram38_run0 :=
  box10541_3_gram38_run0_eq

def box10541_3_gram38 : Tree 12 := .close 6 0x406360324361326063406140
private theorem box10541_3_gram38_checked : box10541_3_gram38.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram38_run (by decide +kernel)

def box10541_3_gram36 : Tree 12 := .split 10 0x6173604363404031438040314380814360434031 4 6 (-63937605559043) box10541_3_gram37 box10541_3_gram38
private theorem box10541_3_gram36_checked : box10541_3_gram36.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram36_run box10541_3_gram36_left_eq box10541_3_gram36_right_eq box10541_3_gram37_checked box10541_3_gram38_checked

private def box10541_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram35_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031))).map Grid.toRows)
private def box10541_3_gram39_run0 : Option (Grid 12) := box10541_3_gram39_run0Rows.map Grid.ofRows
private theorem box10541_3_gram39_run0_eq : (box10541_3_gram35_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031)) = box10541_3_gram39_run0 := by decide +kernel

private theorem box10541_3_gram39_run : box10541_3_gram35_right.bind (run row10541Orientation.signs 13 0x4063604360326340324043104210427660434031743043104031) = box10541_3_gram39_run0 :=
  box10541_3_gram39_run0_eq

def box10541_3_gram39 : Tree 12 := .close 13 0x4063604360326340324043104210427660434031743043104031
private theorem box10541_3_gram39_checked : box10541_3_gram39.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram39_run (by decide +kernel)

def box10541_3_gram35 : Tree 12 := .split 1 0x8694 3 4 (90148770763226) box10541_3_gram36 box10541_3_gram39
private theorem box10541_3_gram35_checked : box10541_3_gram35.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram35_run box10541_3_gram35_left_eq box10541_3_gram35_right_eq box10541_3_gram36_checked box10541_3_gram39_checked

def box10541_3_gram1 : Tree 12 := .split 10 0x4310403143104031438043104031438040314380 4 6 (-111046945961444) box10541_3_gram2 box10541_3_gram35
private theorem box10541_3_gram1_checked : box10541_3_gram1.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram1_run box10541_3_gram1_left_eq box10541_3_gram1_right_eq box10541_3_gram2_checked box10541_3_gram35_checked

private def box10541_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram0_right.bind (run row10541Orientation.signs 13 0x4310403143804310403143804310403143804310607340314380))).map Grid.toRows)
private def box10541_3_gram40_run0 : Option (Grid 12) := box10541_3_gram40_run0Rows.map Grid.ofRows
private theorem box10541_3_gram40_run0_eq : (box10541_3_gram0_right.bind (run row10541Orientation.signs 13 0x4310403143804310403143804310403143804310607340314380)) = box10541_3_gram40_run0 := by decide +kernel

private theorem box10541_3_gram40_run : box10541_3_gram0_right.bind (run row10541Orientation.signs 13 0x4310403143804310403143804310403143804310607340314380) = box10541_3_gram40_run0 :=
  box10541_3_gram40_run0_eq

private def box10541_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box10541_3_gram40_left : Option (Grid 12) := box10541_3_gram40_leftRows.map Grid.ofRows
private theorem box10541_3_gram40_left_eq : splitChild? row10541Orientation.signs box10541_3_gram40_run0 0 0 4 6 (-111046945961444) false = box10541_3_gram40_left := by decide +kernel

private def box10541_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box10541_3_gram40_right : Option (Grid 12) := box10541_3_gram40_rightRows.map Grid.ofRows
private theorem box10541_3_gram40_right_eq : splitChild? row10541Orientation.signs box10541_3_gram40_run0 0 0 4 6 (-111046945961444) true = box10541_3_gram40_right := by decide +kernel

private theorem box10541_3_gram41_run : box10541_3_gram40_left.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram40_left :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram40_left

private def box10541_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_left 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10541_3_gram41_left : Option (Grid 12) := box10541_3_gram41_leftRows.map Grid.ofRows
private theorem box10541_3_gram41_left_eq : splitChild? row10541Orientation.signs box10541_3_gram40_left 0 0 3 4 (90148770763226) false = box10541_3_gram41_left := by decide +kernel

private def box10541_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_left 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10541_3_gram41_right : Option (Grid 12) := box10541_3_gram41_rightRows.map Grid.ofRows
private theorem box10541_3_gram41_right_eq : splitChild? row10541Orientation.signs box10541_3_gram40_left 0 0 3 4 (90148770763226) true = box10541_3_gram41_right := by decide +kernel

private def box10541_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram41_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031))).map Grid.toRows)
private def box10541_3_gram42_run0 : Option (Grid 12) := box10541_3_gram42_run0Rows.map Grid.ofRows
private theorem box10541_3_gram42_run0_eq : (box10541_3_gram41_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031)) = box10541_3_gram42_run0 := by decide +kernel

private theorem box10541_3_gram42_run : box10541_3_gram41_left.bind (run row10541Orientation.signs 13 0x4031438080314031438081434031438040314380934190414031) = box10541_3_gram42_run0 :=
  box10541_3_gram42_run0_eq

private def box10541_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram42_run0 0 0 3 6 (158156286363844) false).map Grid.toRows)
private def box10541_3_gram42_left : Option (Grid 12) := box10541_3_gram42_leftRows.map Grid.ofRows
private theorem box10541_3_gram42_left_eq : splitChild? row10541Orientation.signs box10541_3_gram42_run0 0 0 3 6 (158156286363844) false = box10541_3_gram42_left := by decide +kernel

private def box10541_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram42_run0 0 0 3 6 (158156286363844) true).map Grid.toRows)
private def box10541_3_gram42_right : Option (Grid 12) := box10541_3_gram42_rightRows.map Grid.ofRows
private theorem box10541_3_gram42_right_eq : splitChild? row10541Orientation.signs box10541_3_gram42_run0 0 0 3 6 (158156286363844) true = box10541_3_gram42_right := by decide +kernel

private def box10541_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram42_left.bind (run row10541Orientation.signs 2 0x74307063))).map Grid.toRows)
private def box10541_3_gram43_run0 : Option (Grid 12) := box10541_3_gram43_run0Rows.map Grid.ofRows
private theorem box10541_3_gram43_run0_eq : (box10541_3_gram42_left.bind (run row10541Orientation.signs 2 0x74307063)) = box10541_3_gram43_run0 := by decide +kernel

private theorem box10541_3_gram43_run : box10541_3_gram42_left.bind (run row10541Orientation.signs 2 0x74307063) = box10541_3_gram43_run0 :=
  box10541_3_gram43_run0_eq

private def box10541_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram43_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram43_left : Option (Grid 12) := box10541_3_gram43_leftRows.map Grid.ofRows
private theorem box10541_3_gram43_left_eq : splitChild? row10541Orientation.signs box10541_3_gram43_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram43_left := by decide +kernel

private def box10541_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram43_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram43_right : Option (Grid 12) := box10541_3_gram43_rightRows.map Grid.ofRows
private theorem box10541_3_gram43_right_eq : splitChild? row10541Orientation.signs box10541_3_gram43_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram43_right := by decide +kernel

private def box10541_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram43_left.bind (run row10541Orientation.signs 4 0x908498a4a964a694))).map Grid.toRows)
private def box10541_3_gram44_run0 : Option (Grid 12) := box10541_3_gram44_run0Rows.map Grid.ofRows
private theorem box10541_3_gram44_run0_eq : (box10541_3_gram43_left.bind (run row10541Orientation.signs 4 0x908498a4a964a694)) = box10541_3_gram44_run0 := by decide +kernel

private theorem box10541_3_gram44_run : box10541_3_gram43_left.bind (run row10541Orientation.signs 4 0x908498a4a964a694) = box10541_3_gram44_run0 :=
  box10541_3_gram44_run0_eq

private def box10541_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram44_run0 0 0 3 6 (134601616162643) false).map Grid.toRows)
private def box10541_3_gram44_left : Option (Grid 12) := box10541_3_gram44_leftRows.map Grid.ofRows
private theorem box10541_3_gram44_left_eq : splitChild? row10541Orientation.signs box10541_3_gram44_run0 0 0 3 6 (134601616162643) false = box10541_3_gram44_left := by decide +kernel

private def box10541_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram44_run0 0 0 3 6 (134601616162643) true).map Grid.toRows)
private def box10541_3_gram44_right : Option (Grid 12) := box10541_3_gram44_rightRows.map Grid.ofRows
private theorem box10541_3_gram44_right_eq : splitChild? row10541Orientation.signs box10541_3_gram44_run0 0 0 3 6 (134601616162643) true = box10541_3_gram44_right := by decide +kernel

private def box10541_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram44_left.bind (run row10541Orientation.signs 17 0x31909130931093629062603292713240213072634263324042969271217072637063))).map Grid.toRows)
private def box10541_3_gram45_run0 : Option (Grid 12) := box10541_3_gram45_run0Rows.map Grid.ofRows
private theorem box10541_3_gram45_run0_eq : (box10541_3_gram44_left.bind (run row10541Orientation.signs 17 0x31909130931093629062603292713240213072634263324042969271217072637063)) = box10541_3_gram45_run0 := by decide +kernel

private theorem box10541_3_gram45_run : box10541_3_gram44_left.bind (run row10541Orientation.signs 17 0x31909130931093629062603292713240213072634263324042969271217072637063) = box10541_3_gram45_run0 :=
  box10541_3_gram45_run0_eq

def box10541_3_gram45 : Tree 12 := .close 17 0x31909130931093629062603292713240213072634263324042969271217072637063
private theorem box10541_3_gram45_checked : box10541_3_gram45.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram45_run (by decide +kernel)

private def box10541_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram44_right.bind (run row10541Orientation.signs 13 0x3190938098408094908498a0906292712170a073607372637063))).map Grid.toRows)
private def box10541_3_gram46_run0 : Option (Grid 12) := box10541_3_gram46_run0Rows.map Grid.ofRows
private theorem box10541_3_gram46_run0_eq : (box10541_3_gram44_right.bind (run row10541Orientation.signs 13 0x3190938098408094908498a0906292712170a073607372637063)) = box10541_3_gram46_run0 := by decide +kernel

private theorem box10541_3_gram46_run : box10541_3_gram44_right.bind (run row10541Orientation.signs 13 0x3190938098408094908498a0906292712170a073607372637063) = box10541_3_gram46_run0 :=
  box10541_3_gram46_run0_eq

def box10541_3_gram46 : Tree 12 := .close 13 0x3190938098408094908498a0906292712170a073607372637063
private theorem box10541_3_gram46_checked : box10541_3_gram46.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram46_run (by decide +kernel)

def box10541_3_gram44 : Tree 12 := .split 4 0x908498a4a964a694 3 6 (134601616162643) box10541_3_gram45 box10541_3_gram46
private theorem box10541_3_gram44_checked : box10541_3_gram44.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram44_run box10541_3_gram44_left_eq box10541_3_gram44_right_eq box10541_3_gram45_checked box10541_3_gram46_checked

private def box10541_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram43_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_3_gram47_run0 : Option (Grid 12) := box10541_3_gram47_run0Rows.map Grid.ofRows
private theorem box10541_3_gram47_run0_eq : (box10541_3_gram43_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_3_gram47_run0 := by decide +kernel

private theorem box10541_3_gram47_run : box10541_3_gram43_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_3_gram47_run0 :=
  box10541_3_gram47_run0_eq

private def box10541_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram47_run0 0 0 3 6 (134601616162643) false).map Grid.toRows)
private def box10541_3_gram47_left : Option (Grid 12) := box10541_3_gram47_leftRows.map Grid.ofRows
private theorem box10541_3_gram47_left_eq : splitChild? row10541Orientation.signs box10541_3_gram47_run0 0 0 3 6 (134601616162643) false = box10541_3_gram47_left := by decide +kernel

private def box10541_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram47_run0 0 0 3 6 (134601616162643) true).map Grid.toRows)
private def box10541_3_gram47_right : Option (Grid 12) := box10541_3_gram47_rightRows.map Grid.ofRows
private theorem box10541_3_gram47_right_eq : splitChild? row10541Orientation.signs box10541_3_gram47_run0 0 0 3 6 (134601616162643) true = box10541_3_gram47_right := by decide +kernel

private def box10541_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram47_left.bind (run row10541Orientation.signs 31 0x1073719270627291709192719761903121303210219697647263936290629271213074203210429621969764726392712170326074306130726370636043))).map Grid.toRows)
private def box10541_3_gram48_run0 : Option (Grid 12) := box10541_3_gram48_run0Rows.map Grid.ofRows
private theorem box10541_3_gram48_run0_eq : (box10541_3_gram47_left.bind (run row10541Orientation.signs 31 0x1073719270627291709192719761903121303210219697647263936290629271213074203210429621969764726392712170326074306130726370636043)) = box10541_3_gram48_run0 := by decide +kernel

private theorem box10541_3_gram48_run : box10541_3_gram47_left.bind (run row10541Orientation.signs 31 0x1073719270627291709192719761903121303210219697647263936290629271213074203210429621969764726392712170326074306130726370636043) = box10541_3_gram48_run0 :=
  box10541_3_gram48_run0_eq

def box10541_3_gram48 : Tree 12 := .close 31 0x1073719270627291709192719761903121303210219697647263936290629271213074203210429621969764726392712170326074306130726370636043
private theorem box10541_3_gram48_checked : box10541_3_gram48.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram48_run (by decide +kernel)

private def box10541_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram47_right.bind (run row10541Orientation.signs 17 0x72919761217097647263613232406130742042104296604392712170607372637063))).map Grid.toRows)
private def box10541_3_gram49_run0 : Option (Grid 12) := box10541_3_gram49_run0Rows.map Grid.ofRows
private theorem box10541_3_gram49_run0_eq : (box10541_3_gram47_right.bind (run row10541Orientation.signs 17 0x72919761217097647263613232406130742042104296604392712170607372637063)) = box10541_3_gram49_run0 := by decide +kernel

private theorem box10541_3_gram49_run : box10541_3_gram47_right.bind (run row10541Orientation.signs 17 0x72919761217097647263613232406130742042104296604392712170607372637063) = box10541_3_gram49_run0 :=
  box10541_3_gram49_run0_eq

def box10541_3_gram49 : Tree 12 := .close 17 0x72919761217097647263613232406130742042104296604392712170607372637063
private theorem box10541_3_gram49_checked : box10541_3_gram49.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram49_run (by decide +kernel)

def box10541_3_gram47 : Tree 12 := .split 1 0x9764 3 6 (134601616162643) box10541_3_gram48 box10541_3_gram49
private theorem box10541_3_gram47_checked : box10541_3_gram47.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram43_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram47_run box10541_3_gram47_left_eq box10541_3_gram47_right_eq box10541_3_gram48_checked box10541_3_gram49_checked

def box10541_3_gram43 : Tree 12 := .split 2 0x74307063 4 6 (-158156286363845) box10541_3_gram44 box10541_3_gram47
private theorem box10541_3_gram43_checked : box10541_3_gram43.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram43_run box10541_3_gram43_left_eq box10541_3_gram43_right_eq box10541_3_gram44_checked box10541_3_gram47_checked

private def box10541_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram42_right.bind (run row10541Orientation.signs 11 0x72633210213032102130321074302130327660737063))).map Grid.toRows)
private def box10541_3_gram50_run0 : Option (Grid 12) := box10541_3_gram50_run0Rows.map Grid.ofRows
private theorem box10541_3_gram50_run0_eq : (box10541_3_gram42_right.bind (run row10541Orientation.signs 11 0x72633210213032102130321074302130327660737063)) = box10541_3_gram50_run0 := by decide +kernel

private theorem box10541_3_gram50_run : box10541_3_gram42_right.bind (run row10541Orientation.signs 11 0x72633210213032102130321074302130327660737063) = box10541_3_gram50_run0 :=
  box10541_3_gram50_run0_eq

private def box10541_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram50_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram50_left : Option (Grid 12) := box10541_3_gram50_leftRows.map Grid.ofRows
private theorem box10541_3_gram50_left_eq : splitChild? row10541Orientation.signs box10541_3_gram50_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram50_left := by decide +kernel

private def box10541_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram50_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram50_right : Option (Grid 12) := box10541_3_gram50_rightRows.map Grid.ofRows
private theorem box10541_3_gram50_right_eq : splitChild? row10541Orientation.signs box10541_3_gram50_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram50_right := by decide +kernel

private def box10541_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram50_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_3_gram51_run0 : Option (Grid 12) := box10541_3_gram51_run0Rows.map Grid.ofRows
private theorem box10541_3_gram51_run0_eq : (box10541_3_gram50_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_3_gram51_run0 := by decide +kernel

private theorem box10541_3_gram51_run : box10541_3_gram50_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_3_gram51_run0 :=
  box10541_3_gram51_run0_eq

private def box10541_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram51_run0 0 0 3 6 (181710956565044) false).map Grid.toRows)
private def box10541_3_gram51_left : Option (Grid 12) := box10541_3_gram51_leftRows.map Grid.ofRows
private theorem box10541_3_gram51_left_eq : splitChild? row10541Orientation.signs box10541_3_gram51_run0 0 0 3 6 (181710956565044) false = box10541_3_gram51_left := by decide +kernel

private def box10541_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram51_run0 0 0 3 6 (181710956565044) true).map Grid.toRows)
private def box10541_3_gram51_right : Option (Grid 12) := box10541_3_gram51_rightRows.map Grid.ofRows
private theorem box10541_3_gram51_right_eq : splitChild? row10541Orientation.signs box10541_3_gram51_run0 0 0 3 6 (181710956565044) true = box10541_3_gram51_right := by decide +kernel

private def box10541_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram51_left.bind (run row10541Orientation.signs 5 0x74969721217072637063))).map Grid.toRows)
private def box10541_3_gram52_run0 : Option (Grid 12) := box10541_3_gram52_run0Rows.map Grid.ofRows
private theorem box10541_3_gram52_run0_eq : (box10541_3_gram51_left.bind (run row10541Orientation.signs 5 0x74969721217072637063)) = box10541_3_gram52_run0 := by decide +kernel

private theorem box10541_3_gram52_run : box10541_3_gram51_left.bind (run row10541Orientation.signs 5 0x74969721217072637063) = box10541_3_gram52_run0 :=
  box10541_3_gram52_run0_eq

def box10541_3_gram52 : Tree 12 := .close 5 0x74969721217072637063
private theorem box10541_3_gram52_checked : box10541_3_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram52_run (by decide +kernel)

private def box10541_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram51_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130))).map Grid.toRows)
private def box10541_3_gram53_run0 : Option (Grid 12) := box10541_3_gram53_run0Rows.map Grid.ofRows
private theorem box10541_3_gram53_run0_eq : (box10541_3_gram51_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130)) = box10541_3_gram53_run0 := by decide +kernel

private theorem box10541_3_gram53_run : box10541_3_gram51_right.bind (run row10541Orientation.signs 6 0x321021963276927172616130) = box10541_3_gram53_run0 :=
  box10541_3_gram53_run0_eq

def box10541_3_gram53 : Tree 12 := .close 6 0x321021963276927172616130
private theorem box10541_3_gram53_checked : box10541_3_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram53_run (by decide +kernel)

def box10541_3_gram51 : Tree 12 := .split 1 0x6194 3 6 (181710956565044) box10541_3_gram52 box10541_3_gram53
private theorem box10541_3_gram51_checked : box10541_3_gram51.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram51_run box10541_3_gram51_left_eq box10541_3_gram51_right_eq box10541_3_gram52_checked box10541_3_gram53_checked

private def box10541_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram50_right.bind (run row10541Orientation.signs 1 0x9764))).map Grid.toRows)
private def box10541_3_gram54_run0 : Option (Grid 12) := box10541_3_gram54_run0Rows.map Grid.ofRows
private theorem box10541_3_gram54_run0_eq : (box10541_3_gram50_right.bind (run row10541Orientation.signs 1 0x9764)) = box10541_3_gram54_run0 := by decide +kernel

private theorem box10541_3_gram54_run : box10541_3_gram50_right.bind (run row10541Orientation.signs 1 0x9764) = box10541_3_gram54_run0 :=
  box10541_3_gram54_run0_eq

private def box10541_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram54_run0 0 0 3 6 (181710956565044) false).map Grid.toRows)
private def box10541_3_gram54_left : Option (Grid 12) := box10541_3_gram54_leftRows.map Grid.ofRows
private theorem box10541_3_gram54_left_eq : splitChild? row10541Orientation.signs box10541_3_gram54_run0 0 0 3 6 (181710956565044) false = box10541_3_gram54_left := by decide +kernel

private def box10541_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram54_run0 0 0 3 6 (181710956565044) true).map Grid.toRows)
private def box10541_3_gram54_right : Option (Grid 12) := box10541_3_gram54_rightRows.map Grid.ofRows
private theorem box10541_3_gram54_right_eq : splitChild? row10541Orientation.signs box10541_3_gram54_run0 0 0 3 6 (181710956565044) true = box10541_3_gram54_right := by decide +kernel

private def box10541_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram54_left.bind (run row10541Orientation.signs 10 0x9310937690629271907190419721217072637063))).map Grid.toRows)
private def box10541_3_gram55_run0 : Option (Grid 12) := box10541_3_gram55_run0Rows.map Grid.ofRows
private theorem box10541_3_gram55_run0_eq : (box10541_3_gram54_left.bind (run row10541Orientation.signs 10 0x9310937690629271907190419721217072637063)) = box10541_3_gram55_run0 := by decide +kernel

private theorem box10541_3_gram55_run : box10541_3_gram54_left.bind (run row10541Orientation.signs 10 0x9310937690629271907190419721217072637063) = box10541_3_gram55_run0 :=
  box10541_3_gram55_run0_eq

def box10541_3_gram55 : Tree 12 := .close 10 0x9310937690629271907190419721217072637063
private theorem box10541_3_gram55_checked : box10541_3_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram55_run (by decide +kernel)

private def box10541_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram54_right.bind (run row10541Orientation.signs 8 0x96719761972172606130213032766073))).map Grid.toRows)
private def box10541_3_gram56_run0 : Option (Grid 12) := box10541_3_gram56_run0Rows.map Grid.ofRows
private theorem box10541_3_gram56_run0_eq : (box10541_3_gram54_right.bind (run row10541Orientation.signs 8 0x96719761972172606130213032766073)) = box10541_3_gram56_run0 := by decide +kernel

private theorem box10541_3_gram56_run : box10541_3_gram54_right.bind (run row10541Orientation.signs 8 0x96719761972172606130213032766073) = box10541_3_gram56_run0 :=
  box10541_3_gram56_run0_eq

def box10541_3_gram56 : Tree 12 := .close 8 0x96719761972172606130213032766073
private theorem box10541_3_gram56_checked : box10541_3_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram56_run (by decide +kernel)

def box10541_3_gram54 : Tree 12 := .split 1 0x9764 3 6 (181710956565044) box10541_3_gram55 box10541_3_gram56
private theorem box10541_3_gram54_checked : box10541_3_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram54_run box10541_3_gram54_left_eq box10541_3_gram54_right_eq box10541_3_gram55_checked box10541_3_gram56_checked

def box10541_3_gram50 : Tree 12 := .split 11 0x72633210213032102130321074302130327660737063 4 6 (-158156286363845) box10541_3_gram51 box10541_3_gram54
private theorem box10541_3_gram50_checked : box10541_3_gram50.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram50_run box10541_3_gram50_left_eq box10541_3_gram50_right_eq box10541_3_gram51_checked box10541_3_gram54_checked

def box10541_3_gram42 : Tree 12 := .split 13 0x4031438080314031438081434031438040314380934190414031 3 6 (158156286363844) box10541_3_gram43 box10541_3_gram50
private theorem box10541_3_gram42_checked : box10541_3_gram42.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram42_run box10541_3_gram42_left_eq box10541_3_gram42_right_eq box10541_3_gram43_checked box10541_3_gram50_checked

private def box10541_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram41_right.bind (run row10541Orientation.signs 6 0x708380434310403143104031))).map Grid.toRows)
private def box10541_3_gram57_run0 : Option (Grid 12) := box10541_3_gram57_run0Rows.map Grid.ofRows
private theorem box10541_3_gram57_run0_eq : (box10541_3_gram41_right.bind (run row10541Orientation.signs 6 0x708380434310403143104031)) = box10541_3_gram57_run0 := by decide +kernel

private theorem box10541_3_gram57_run : box10541_3_gram41_right.bind (run row10541Orientation.signs 6 0x708380434310403143104031) = box10541_3_gram57_run0 :=
  box10541_3_gram57_run0_eq

private def box10541_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram57_run0 0 0 3 6 (158156286363844) false).map Grid.toRows)
private def box10541_3_gram57_left : Option (Grid 12) := box10541_3_gram57_leftRows.map Grid.ofRows
private theorem box10541_3_gram57_left_eq : splitChild? row10541Orientation.signs box10541_3_gram57_run0 0 0 3 6 (158156286363844) false = box10541_3_gram57_left := by decide +kernel

private def box10541_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram57_run0 0 0 3 6 (158156286363844) true).map Grid.toRows)
private def box10541_3_gram57_right : Option (Grid 12) := box10541_3_gram57_rightRows.map Grid.ofRows
private theorem box10541_3_gram57_right_eq : splitChild? row10541Orientation.signs box10541_3_gram57_run0 0 0 3 6 (158156286363844) true = box10541_3_gram57_right := by decide +kernel

private def box10541_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram57_left.bind (run row10541Orientation.signs 11 0x61306073743070838143a04380434310726370634031))).map Grid.toRows)
private def box10541_3_gram58_run0 : Option (Grid 12) := box10541_3_gram58_run0Rows.map Grid.ofRows
private theorem box10541_3_gram58_run0_eq : (box10541_3_gram57_left.bind (run row10541Orientation.signs 11 0x61306073743070838143a04380434310726370634031)) = box10541_3_gram58_run0 := by decide +kernel

private theorem box10541_3_gram58_run : box10541_3_gram57_left.bind (run row10541Orientation.signs 11 0x61306073743070838143a04380434310726370634031) = box10541_3_gram58_run0 :=
  box10541_3_gram58_run0_eq

private def box10541_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram58_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box10541_3_gram58_left : Option (Grid 12) := box10541_3_gram58_leftRows.map Grid.ofRows
private theorem box10541_3_gram58_left_eq : splitChild? row10541Orientation.signs box10541_3_gram58_run0 0 0 4 6 (-158156286363845) false = box10541_3_gram58_left := by decide +kernel

private def box10541_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram58_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box10541_3_gram58_right : Option (Grid 12) := box10541_3_gram58_rightRows.map Grid.ofRows
private theorem box10541_3_gram58_right_eq : splitChild? row10541Orientation.signs box10541_3_gram58_run0 0 0 4 6 (-158156286363845) true = box10541_3_gram58_right := by decide +kernel

private def box10541_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram58_left.bind (run row10541Orientation.signs 10 0x97646073708387a3a3949384749698a4a964a643))).map Grid.toRows)
private def box10541_3_gram59_run0 : Option (Grid 12) := box10541_3_gram59_run0Rows.map Grid.ofRows
private theorem box10541_3_gram59_run0_eq : (box10541_3_gram58_left.bind (run row10541Orientation.signs 10 0x97646073708387a3a3949384749698a4a964a643)) = box10541_3_gram59_run0 := by decide +kernel

private theorem box10541_3_gram59_run : box10541_3_gram58_left.bind (run row10541Orientation.signs 10 0x97646073708387a3a3949384749698a4a964a643) = box10541_3_gram59_run0 :=
  box10541_3_gram59_run0_eq

private def box10541_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram59_run0 0 0 3 6 (134601616162643) false).map Grid.toRows)
private def box10541_3_gram59_left : Option (Grid 12) := box10541_3_gram59_leftRows.map Grid.ofRows
private theorem box10541_3_gram59_left_eq : splitChild? row10541Orientation.signs box10541_3_gram59_run0 0 0 3 6 (134601616162643) false = box10541_3_gram59_left := by decide +kernel

private def box10541_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram59_run0 0 0 3 6 (134601616162643) true).map Grid.toRows)
private def box10541_3_gram59_right : Option (Grid 12) := box10541_3_gram59_rightRows.map Grid.ofRows
private theorem box10541_3_gram59_right_eq : splitChild? row10541Orientation.signs box10541_3_gram59_run0 0 0 3 6 (134601616162643) true = box10541_3_gram59_right := by decide +kernel

private def box10541_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063))).map Grid.toRows)
private def box10541_3_gram60_run0 : Option (Grid 12) := box10541_3_gram60_run0Rows.map Grid.ofRows
private theorem box10541_3_gram60_run0_eq : (box10541_3_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063)) = box10541_3_gram60_run0 := by decide +kernel

private theorem box10541_3_gram60_run : box10541_3_gram59_left.bind (run row10541Orientation.signs 8 0xa9809840906292712170a07372637063) = box10541_3_gram60_run0 :=
  box10541_3_gram60_run0_eq

def box10541_3_gram60 : Tree 12 := .close 8 0xa9809840906292712170a07372637063
private theorem box10541_3_gram60_checked : box10541_3_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram60_run (by decide +kernel)

private def box10541_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram59_right.bind (run row10541Orientation.signs 7 0x8094906292712170607372637063))).map Grid.toRows)
private def box10541_3_gram61_run0 : Option (Grid 12) := box10541_3_gram61_run0Rows.map Grid.ofRows
private theorem box10541_3_gram61_run0_eq : (box10541_3_gram59_right.bind (run row10541Orientation.signs 7 0x8094906292712170607372637063)) = box10541_3_gram61_run0 := by decide +kernel

private theorem box10541_3_gram61_run : box10541_3_gram59_right.bind (run row10541Orientation.signs 7 0x8094906292712170607372637063) = box10541_3_gram61_run0 :=
  box10541_3_gram61_run0_eq

def box10541_3_gram61 : Tree 12 := .close 7 0x8094906292712170607372637063
private theorem box10541_3_gram61_checked : box10541_3_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram61_run (by decide +kernel)

def box10541_3_gram59 : Tree 12 := .split 10 0x97646073708387a3a3949384749698a4a964a643 3 6 (134601616162643) box10541_3_gram60 box10541_3_gram61
private theorem box10541_3_gram59_checked : box10541_3_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram59_run box10541_3_gram59_left_eq box10541_3_gram59_right_eq box10541_3_gram60_checked box10541_3_gram61_checked

private def box10541_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140))).map Grid.toRows)
private def box10541_3_gram62_run0 : Option (Grid 12) := box10541_3_gram62_run0Rows.map Grid.ofRows
private theorem box10541_3_gram62_run0_eq : (box10541_3_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140)) = box10541_3_gram62_run0 := by decide +kernel

private theorem box10541_3_gram62_run : box10541_3_gram58_right.bind (run row10541Orientation.signs 7 0x9084906298719271976197646140) = box10541_3_gram62_run0 :=
  box10541_3_gram62_run0_eq

def box10541_3_gram62 : Tree 12 := .close 7 0x9084906298719271976197646140
private theorem box10541_3_gram62_checked : box10541_3_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram62_run (by decide +kernel)

def box10541_3_gram58 : Tree 12 := .split 11 0x61306073743070838143a04380434310726370634031 4 6 (-158156286363845) box10541_3_gram59 box10541_3_gram62
private theorem box10541_3_gram58_checked : box10541_3_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram58_run box10541_3_gram58_left_eq box10541_3_gram58_right_eq box10541_3_gram59_checked box10541_3_gram62_checked

private def box10541_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram57_right.bind (run row10541Orientation.signs 14 0x43204296927172617260614061302130327670836073706380434031))).map Grid.toRows)
private def box10541_3_gram63_run0 : Option (Grid 12) := box10541_3_gram63_run0Rows.map Grid.ofRows
private theorem box10541_3_gram63_run0_eq : (box10541_3_gram57_right.bind (run row10541Orientation.signs 14 0x43204296927172617260614061302130327670836073706380434031)) = box10541_3_gram63_run0 := by decide +kernel

private theorem box10541_3_gram63_run : box10541_3_gram57_right.bind (run row10541Orientation.signs 14 0x43204296927172617260614061302130327670836073706380434031) = box10541_3_gram63_run0 :=
  box10541_3_gram63_run0_eq

def box10541_3_gram63 : Tree 12 := .close 14 0x43204296927172617260614061302130327670836073706380434031
private theorem box10541_3_gram63_checked : box10541_3_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram63_run (by decide +kernel)

def box10541_3_gram57 : Tree 12 := .split 6 0x708380434310403143104031 3 6 (158156286363844) box10541_3_gram58 box10541_3_gram63
private theorem box10541_3_gram57_checked : box10541_3_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram57_run box10541_3_gram57_left_eq box10541_3_gram57_right_eq box10541_3_gram58_checked box10541_3_gram63_checked

def box10541_3_gram41 : Tree 12 := .split 0 0x0 3 4 (90148770763226) box10541_3_gram42 box10541_3_gram57
private theorem box10541_3_gram41_checked : box10541_3_gram41.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram41_run box10541_3_gram41_left_eq box10541_3_gram41_right_eq box10541_3_gram42_checked box10541_3_gram57_checked

private theorem box10541_3_gram64_run : box10541_3_gram40_right.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram40_right :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram40_right

private def box10541_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_right 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10541_3_gram64_left : Option (Grid 12) := box10541_3_gram64_leftRows.map Grid.ofRows
private theorem box10541_3_gram64_left_eq : splitChild? row10541Orientation.signs box10541_3_gram40_right 0 0 3 4 (90148770763226) false = box10541_3_gram64_left := by decide +kernel

private def box10541_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram40_right 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10541_3_gram64_right : Option (Grid 12) := box10541_3_gram64_rightRows.map Grid.ofRows
private theorem box10541_3_gram64_right_eq : splitChild? row10541Orientation.signs box10541_3_gram40_right 0 0 3 4 (90148770763226) true = box10541_3_gram64_right := by decide +kernel

private def box10541_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380))).map Grid.toRows)
private def box10541_3_gram65_run0 : Option (Grid 12) := box10541_3_gram65_run0Rows.map Grid.ofRows
private theorem box10541_3_gram65_run0_eq : (box10541_3_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380)) = box10541_3_gram65_run0 := by decide +kernel

private theorem box10541_3_gram65_run : box10541_3_gram64_left.bind (run row10541Orientation.signs 4 0x4031438040314380) = box10541_3_gram65_run0 :=
  box10541_3_gram65_run0_eq

private def box10541_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram65_run0 0 0 3 6 (158156286363844) false).map Grid.toRows)
private def box10541_3_gram65_left : Option (Grid 12) := box10541_3_gram65_leftRows.map Grid.ofRows
private theorem box10541_3_gram65_left_eq : splitChild? row10541Orientation.signs box10541_3_gram65_run0 0 0 3 6 (158156286363844) false = box10541_3_gram65_left := by decide +kernel

private def box10541_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram65_run0 0 0 3 6 (158156286363844) true).map Grid.toRows)
private def box10541_3_gram65_right : Option (Grid 12) := box10541_3_gram65_rightRows.map Grid.ofRows
private theorem box10541_3_gram65_right_eq : splitChild? row10541Orientation.signs box10541_3_gram65_run0 0 0 3 6 (158156286363844) true = box10541_3_gram65_right := by decide +kernel

private def box10541_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram65_left.bind (run row10541Orientation.signs 5 0x60434031436063406043))).map Grid.toRows)
private def box10541_3_gram66_run0 : Option (Grid 12) := box10541_3_gram66_run0Rows.map Grid.ofRows
private theorem box10541_3_gram66_run0_eq : (box10541_3_gram65_left.bind (run row10541Orientation.signs 5 0x60434031436063406043)) = box10541_3_gram66_run0 := by decide +kernel

private theorem box10541_3_gram66_run : box10541_3_gram65_left.bind (run row10541Orientation.signs 5 0x60434031436063406043) = box10541_3_gram66_run0 :=
  box10541_3_gram66_run0_eq

def box10541_3_gram66 : Tree 12 := .close 5 0x60434031436063406043
private theorem box10541_3_gram66_checked : box10541_3_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram66_run (by decide +kernel)

private def box10541_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram65_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_3_gram67_run0 : Option (Grid 12) := box10541_3_gram67_run0Rows.map Grid.ofRows
private theorem box10541_3_gram67_run0_eq : (box10541_3_gram65_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_3_gram67_run0 := by decide +kernel

private theorem box10541_3_gram67_run : box10541_3_gram65_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_3_gram67_run0 :=
  box10541_3_gram67_run0_eq

private def box10541_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram67_run0 0 0 4 6 (-67538668978924) false).map Grid.toRows)
private def box10541_3_gram67_left : Option (Grid 12) := box10541_3_gram67_leftRows.map Grid.ofRows
private theorem box10541_3_gram67_left_eq : splitChild? row10541Orientation.signs box10541_3_gram67_run0 0 0 4 6 (-67538668978924) false = box10541_3_gram67_left := by decide +kernel

private def box10541_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram67_run0 0 0 4 6 (-67538668978924) true).map Grid.toRows)
private def box10541_3_gram67_right : Option (Grid 12) := box10541_3_gram67_rightRows.map Grid.ofRows
private theorem box10541_3_gram67_right_eq : splitChild? row10541Orientation.signs box10541_3_gram67_run0 0 0 4 6 (-67538668978924) true = box10541_3_gram67_right := by decide +kernel

private theorem box10541_3_gram68_run : box10541_3_gram67_left.bind (run row10541Orientation.signs 0 0x0) = box10541_3_gram67_left :=
  run_from_zero row10541Orientation.signs 0 box10541_3_gram67_left

private def box10541_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram67_left 0 0 3 6 (181710956565044) false).map Grid.toRows)
private def box10541_3_gram68_left : Option (Grid 12) := box10541_3_gram68_leftRows.map Grid.ofRows
private theorem box10541_3_gram68_left_eq : splitChild? row10541Orientation.signs box10541_3_gram67_left 0 0 3 6 (181710956565044) false = box10541_3_gram68_left := by decide +kernel

private def box10541_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_3_gram67_left 0 0 3 6 (181710956565044) true).map Grid.toRows)
private def box10541_3_gram68_right : Option (Grid 12) := box10541_3_gram68_rightRows.map Grid.ofRows
private theorem box10541_3_gram68_right_eq : splitChild? row10541Orientation.signs box10541_3_gram67_left 0 0 3 6 (181710956565044) true = box10541_3_gram68_right := by decide +kernel

private def box10541_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043))).map Grid.toRows)
private def box10541_3_gram69_run0 : Option (Grid 12) := box10541_3_gram69_run0Rows.map Grid.ofRows
private theorem box10541_3_gram69_run0_eq : (box10541_3_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043)) = box10541_3_gram69_run0 := by decide +kernel

private theorem box10541_3_gram69_run : box10541_3_gram68_left.bind (run row10541Orientation.signs 7 0x9761972121707260613070636043) = box10541_3_gram69_run0 :=
  box10541_3_gram69_run0_eq

def box10541_3_gram69 : Tree 12 := .close 7 0x9761972121707260613070636043
private theorem box10541_3_gram69_checked : box10541_3_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box10541_3_gram69_run (by decide +kernel)

private def box10541_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063))).map Grid.toRows)
private def box10541_3_gram70_run0 : Option (Grid 12) := box10541_3_gram70_run0Rows.map Grid.ofRows
private theorem box10541_3_gram70_run0_eq : (box10541_3_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063)) = box10541_3_gram70_run0 := by decide +kernel

private theorem box10541_3_gram70_run : box10541_3_gram68_right.bind (run row10541Orientation.signs 9 0x769197619721726061302130327660737063) = box10541_3_gram70_run0 :=
  box10541_3_gram70_run0_eq

def box10541_3_gram70 : Tree 12 := .close 9 0x769197619721726061302130327660737063
private theorem box10541_3_gram70_checked : box10541_3_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram70_run (by decide +kernel)

def box10541_3_gram68 : Tree 12 := .split 0 0x0 3 6 (181710956565044) box10541_3_gram69 box10541_3_gram70
private theorem box10541_3_gram68_checked : box10541_3_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram67_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram68_run box10541_3_gram68_left_eq box10541_3_gram68_right_eq box10541_3_gram69_checked box10541_3_gram70_checked

private def box10541_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram67_right.bind (run row10541Orientation.signs 3 0x643060436340))).map Grid.toRows)
private def box10541_3_gram71_run0 : Option (Grid 12) := box10541_3_gram71_run0Rows.map Grid.ofRows
private theorem box10541_3_gram71_run0_eq : (box10541_3_gram67_right.bind (run row10541Orientation.signs 3 0x643060436340)) = box10541_3_gram71_run0 := by decide +kernel

private theorem box10541_3_gram71_run : box10541_3_gram67_right.bind (run row10541Orientation.signs 3 0x643060436340) = box10541_3_gram71_run0 :=
  box10541_3_gram71_run0_eq

def box10541_3_gram71 : Tree 12 := .close 3 0x643060436340
private theorem box10541_3_gram71_checked : box10541_3_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram71_run (by decide +kernel)

def box10541_3_gram67 : Tree 12 := .split 1 0x6073 4 6 (-67538668978924) box10541_3_gram68 box10541_3_gram71
private theorem box10541_3_gram67_checked : box10541_3_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram67_run box10541_3_gram67_left_eq box10541_3_gram67_right_eq box10541_3_gram68_checked box10541_3_gram71_checked

def box10541_3_gram65 : Tree 12 := .split 4 0x4031438040314380 3 6 (158156286363844) box10541_3_gram66 box10541_3_gram67
private theorem box10541_3_gram65_checked : box10541_3_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box10541_3_gram65_run box10541_3_gram65_left_eq box10541_3_gram65_right_eq box10541_3_gram66_checked box10541_3_gram67_checked

private def box10541_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram64_right.bind (run row10541Orientation.signs 32 0x906490626042927142312130642072a842769764607374a29041823142314031634032402130642043107083607381438043423140313240823021304310708380434231403132404310421042764031743043104031))).map Grid.toRows)
private def box10541_3_gram72_run0 : Option (Grid 12) := box10541_3_gram72_run0Rows.map Grid.ofRows
private theorem box10541_3_gram72_run0_eq : (box10541_3_gram64_right.bind (run row10541Orientation.signs 32 0x906490626042927142312130642072a842769764607374a29041823142314031634032402130642043107083607381438043423140313240823021304310708380434231403132404310421042764031743043104031)) = box10541_3_gram72_run0 := by decide +kernel

private def box10541_3_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_3_gram72_run0.bind (run row10541Orientation.signs 11 0x906490626042927142312130642072a8427697646073))).map Grid.toRows)
private def box10541_3_gram72_run32 : Option (Grid 12) := box10541_3_gram72_run32Rows.map Grid.ofRows
private theorem box10541_3_gram72_run32_eq : (box10541_3_gram72_run0.bind (run row10541Orientation.signs 11 0x906490626042927142312130642072a8427697646073)) = box10541_3_gram72_run32 := by decide +kernel

private theorem box10541_3_gram72_run : box10541_3_gram64_right.bind (run row10541Orientation.signs 43 0x906490626042927142312130642072a842769764607374a29041823142314031634032402130642043107083607381438043423140313240823021304310708380434231403132404310421042764031743043104031) = box10541_3_gram72_run32 :=
  run_from_eq row10541Orientation.signs 32 11 0x906490626042927142312130642072a842769764607374a29041823142314031634032402130642043107083607381438043423140313240823021304310708380434231403132404310421042764031743043104031 box10541_3_gram72_run0_eq (box10541_3_gram72_run32_eq)

def box10541_3_gram72 : Tree 12 := .close 43 0x906490626042927142312130642072a842769764607374a29041823142314031634032402130642043107083607381438043423140313240823021304310708380434231403132404310421042764031743043104031
private theorem box10541_3_gram72_checked : box10541_3_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box10541_3_gram72_run (by decide +kernel)

def box10541_3_gram64 : Tree 12 := .split 0 0x0 3 4 (90148770763226) box10541_3_gram65 box10541_3_gram72
private theorem box10541_3_gram64_checked : box10541_3_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram64_run box10541_3_gram64_left_eq box10541_3_gram64_right_eq box10541_3_gram65_checked box10541_3_gram72_checked

def box10541_3_gram40 : Tree 12 := .split 13 0x4310403143804310403143804310403143804310607340314380 4 6 (-111046945961444) box10541_3_gram41 box10541_3_gram64
private theorem box10541_3_gram40_checked : box10541_3_gram40.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_3_gram40_run box10541_3_gram40_left_eq box10541_3_gram40_right_eq box10541_3_gram41_checked box10541_3_gram64_checked

def box10541_3_gram0 : Tree 12 := .split 13 0x321070832130321087a321303210a38787a321303210a0832130 3 6 (111046945961443) box10541_3_gram1 box10541_3_gram40
private theorem box10541_3_gram0_checked : box10541_3_gram0.checkToFrom row10541Orientation.signs (fun _ => false) box10541_3_start = true :=
  Tree.checkToFrom_split_eq box10541_3_gram0_run box10541_3_gram0_left_eq box10541_3_gram0_right_eq box10541_3_gram1_checked box10541_3_gram40_checked

def box10541_3 : CoherenceTree 12 := .box box10541_3_gram0

theorem box10541_3_checked : box10541_3.withAngles row10541Pattern row10541Orientation.signs row10541Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10541Pattern) (s := row10541Orientation.signs) (cuts := row10541Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10541_3_gram0)
    box10541_3_start_eq box10541_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

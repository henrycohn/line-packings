module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13302_8_start : Option (Grid 12) := box13302_8_startRows.map Grid.ofRows
private theorem box13302_8_start_eq : (some (angleStart row13302Pattern row13302Cuts (206743370393976, 207112806300908))) = box13302_8_start := by decide +kernel

private def box13302_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_start.bind (run row13302Orientation.signs 13 0x605221303210506260522130321084a9428561a4a08350622130))).map Grid.toRows)
private def box13302_8_gram0_run0 : Option (Grid 12) := box13302_8_gram0_run0Rows.map Grid.ofRows
private theorem box13302_8_gram0_run0_eq : (box13302_8_start.bind (run row13302Orientation.signs 13 0x605221303210506260522130321084a9428561a4a08350622130)) = box13302_8_gram0_run0 := by decide +kernel

private theorem box13302_8_gram0_run : box13302_8_start.bind (run row13302Orientation.signs 13 0x605221303210506260522130321084a9428561a4a08350622130) = box13302_8_gram0_run0 :=
  box13302_8_gram0_run0_eq

private def box13302_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram0_run0 0 0 3 10 (-114671920349500) false).map Grid.toRows)
private def box13302_8_gram0_left : Option (Grid 12) := box13302_8_gram0_leftRows.map Grid.ofRows
private theorem box13302_8_gram0_left_eq : splitChild? row13302Orientation.signs box13302_8_gram0_run0 0 0 3 10 (-114671920349500) false = box13302_8_gram0_left := by decide +kernel

private def box13302_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram0_run0 0 0 3 10 (-114671920349500) true).map Grid.toRows)
private def box13302_8_gram0_right : Option (Grid 12) := box13302_8_gram0_rightRows.map Grid.ofRows
private theorem box13302_8_gram0_right_eq : splitChild? row13302Orientation.signs box13302_8_gram0_run0 0 0 3 10 (-114671920349500) true = box13302_8_gram0_right := by decide +kernel

private def box13302_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram0_left.bind (run row13302Orientation.signs 24 0x506260525062605260845062403143a563a4a3946084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1))).map Grid.toRows)
private def box13302_8_gram1_run0 : Option (Grid 12) := box13302_8_gram1_run0Rows.map Grid.ofRows
private theorem box13302_8_gram1_run0_eq : (box13302_8_gram0_left.bind (run row13302Orientation.signs 24 0x506260525062605260845062403143a563a4a3946084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1)) = box13302_8_gram1_run0 := by decide +kernel

private theorem box13302_8_gram1_run : box13302_8_gram0_left.bind (run row13302Orientation.signs 24 0x506260525062605260845062403143a563a4a3946084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1) = box13302_8_gram1_run0 :=
  box13302_8_gram1_run0_eq

private def box13302_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram1_run0 0 0 3 4 (61895170875256) false).map Grid.toRows)
private def box13302_8_gram1_left : Option (Grid 12) := box13302_8_gram1_leftRows.map Grid.ofRows
private theorem box13302_8_gram1_left_eq : splitChild? row13302Orientation.signs box13302_8_gram1_run0 0 0 3 4 (61895170875256) false = box13302_8_gram1_left := by decide +kernel

private def box13302_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram1_run0 0 0 3 4 (61895170875256) true).map Grid.toRows)
private def box13302_8_gram1_right : Option (Grid 12) := box13302_8_gram1_rightRows.map Grid.ofRows
private theorem box13302_8_gram1_right_eq : splitChild? row13302Orientation.signs box13302_8_gram1_run0 0 0 3 4 (61895170875256) true = box13302_8_gram1_right := by decide +kernel

private def box13302_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram1_left.bind (run row13302Orientation.signs 6 0x643063a46043403163808640))).map Grid.toRows)
private def box13302_8_gram2_run0 : Option (Grid 12) := box13302_8_gram2_run0Rows.map Grid.ofRows
private theorem box13302_8_gram2_run0_eq : (box13302_8_gram1_left.bind (run row13302Orientation.signs 6 0x643063a46043403163808640)) = box13302_8_gram2_run0 := by decide +kernel

private theorem box13302_8_gram2_run : box13302_8_gram1_left.bind (run row13302Orientation.signs 6 0x643063a46043403163808640) = box13302_8_gram2_run0 :=
  box13302_8_gram2_run0_eq

def box13302_8_gram2 : Tree 12 := .close 6 0x643063a46043403163808640
private theorem box13302_8_gram2_checked : box13302_8_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_8_gram2_run (by decide +kernel)

private def box13302_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043605240318640))).map Grid.toRows)
private def box13302_8_gram3_run0 : Option (Grid 12) := box13302_8_gram3_run0Rows.map Grid.ofRows
private theorem box13302_8_gram3_run0_eq : (box13302_8_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043605240318640)) = box13302_8_gram3_run0 := by decide +kernel

private theorem box13302_8_gram3_run : box13302_8_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043605240318640) = box13302_8_gram3_run0 :=
  box13302_8_gram3_run0_eq

def box13302_8_gram3 : Tree 12 := .close 11 0x806586a4a8945064605484a354a38043605240318640
private theorem box13302_8_gram3_checked : box13302_8_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram3_run (by decide +kernel)

def box13302_8_gram1 : Tree 12 := .split 24 0x506260525062605260845062403143a563a4a3946084a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1 3 4 (61895170875256) box13302_8_gram2 box13302_8_gram3
private theorem box13302_8_gram1_checked : box13302_8_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_8_gram1_run box13302_8_gram1_left_eq box13302_8_gram1_right_eq box13302_8_gram2_checked box13302_8_gram3_checked

private theorem box13302_8_gram4_run : box13302_8_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_8_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_8_gram0_right

private def box13302_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram0_right 0 0 3 4 (106135562616473) false).map Grid.toRows)
private def box13302_8_gram4_left : Option (Grid 12) := box13302_8_gram4_leftRows.map Grid.ofRows
private theorem box13302_8_gram4_left_eq : splitChild? row13302Orientation.signs box13302_8_gram0_right 0 0 3 4 (106135562616473) false = box13302_8_gram4_left := by decide +kernel

private def box13302_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram0_right 0 0 3 4 (106135562616473) true).map Grid.toRows)
private def box13302_8_gram4_right : Option (Grid 12) := box13302_8_gram4_rightRows.map Grid.ofRows
private theorem box13302_8_gram4_right_eq : splitChild? row13302Orientation.signs box13302_8_gram0_right 0 0 3 4 (106135562616473) true = box13302_8_gram4_right := by decide +kernel

private theorem box13302_8_gram5_run : box13302_8_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_8_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_8_gram4_left

private def box13302_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram4_left 0 0 3 10 (-68451477373796) false).map Grid.toRows)
private def box13302_8_gram5_left : Option (Grid 12) := box13302_8_gram5_leftRows.map Grid.ofRows
private theorem box13302_8_gram5_left_eq : splitChild? row13302Orientation.signs box13302_8_gram4_left 0 0 3 10 (-68451477373796) false = box13302_8_gram5_left := by decide +kernel

private def box13302_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram4_left 0 0 3 10 (-68451477373796) true).map Grid.toRows)
private def box13302_8_gram5_right : Option (Grid 12) := box13302_8_gram5_rightRows.map Grid.ofRows
private theorem box13302_8_gram5_right_eq : splitChild? row13302Orientation.signs box13302_8_gram4_left 0 0 3 10 (-68451477373796) true = box13302_8_gram5_right := by decide +kernel

private def box13302_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram5_left.bind (run row13302Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13302_8_gram6_run0 : Option (Grid 12) := box13302_8_gram6_run0Rows.map Grid.ofRows
private theorem box13302_8_gram6_run0_eq : (box13302_8_gram5_left.bind (run row13302Orientation.signs 1 0xa083)) = box13302_8_gram6_run0 := by decide +kernel

private theorem box13302_8_gram6_run : box13302_8_gram5_left.bind (run row13302Orientation.signs 1 0xa083) = box13302_8_gram6_run0 :=
  box13302_8_gram6_run0_eq

private def box13302_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram6_run0 0 0 3 4 (64183298507282) false).map Grid.toRows)
private def box13302_8_gram6_left : Option (Grid 12) := box13302_8_gram6_leftRows.map Grid.ofRows
private theorem box13302_8_gram6_left_eq : splitChild? row13302Orientation.signs box13302_8_gram6_run0 0 0 3 4 (64183298507282) false = box13302_8_gram6_left := by decide +kernel

private def box13302_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram6_run0 0 0 3 4 (64183298507282) true).map Grid.toRows)
private def box13302_8_gram6_right : Option (Grid 12) := box13302_8_gram6_rightRows.map Grid.ofRows
private theorem box13302_8_gram6_right_eq : splitChild? row13302Orientation.signs box13302_8_gram6_run0 0 0 3 4 (64183298507282) true = box13302_8_gram6_right := by decide +kernel

private def box13302_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box13302_8_gram7_run0 : Option (Grid 12) := box13302_8_gram7_run0Rows.map Grid.ofRows
private theorem box13302_8_gram7_run0_eq : (box13302_8_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031)) = box13302_8_gram7_run0 := by decide +kernel

private theorem box13302_8_gram7_run : box13302_8_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031) = box13302_8_gram7_run0 :=
  box13302_8_gram7_run0_eq

private def box13302_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram7_run0 0 0 3 10 (-91561698861648) false).map Grid.toRows)
private def box13302_8_gram7_left : Option (Grid 12) := box13302_8_gram7_leftRows.map Grid.ofRows
private theorem box13302_8_gram7_left_eq : splitChild? row13302Orientation.signs box13302_8_gram7_run0 0 0 3 10 (-91561698861648) false = box13302_8_gram7_left := by decide +kernel

private def box13302_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram7_run0 0 0 3 10 (-91561698861648) true).map Grid.toRows)
private def box13302_8_gram7_right : Option (Grid 12) := box13302_8_gram7_rightRows.map Grid.ofRows
private theorem box13302_8_gram7_right_eq : splitChild? row13302Orientation.signs box13302_8_gram7_run0 0 0 3 10 (-91561698861648) true = box13302_8_gram7_right := by decide +kernel

private def box13302_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram7_left.bind (run row13302Orientation.signs 15 0x63106052634061306043506263a060a3a0316380864084a963a4a083a831))).map Grid.toRows)
private def box13302_8_gram8_run0 : Option (Grid 12) := box13302_8_gram8_run0Rows.map Grid.ofRows
private theorem box13302_8_gram8_run0_eq : (box13302_8_gram7_left.bind (run row13302Orientation.signs 15 0x63106052634061306043506263a060a3a0316380864084a963a4a083a831)) = box13302_8_gram8_run0 := by decide +kernel

private theorem box13302_8_gram8_run : box13302_8_gram7_left.bind (run row13302Orientation.signs 15 0x63106052634061306043506263a060a3a0316380864084a963a4a083a831) = box13302_8_gram8_run0 :=
  box13302_8_gram8_run0_eq

def box13302_8_gram8 : Tree 12 := .close 15 0x63106052634061306043506263a060a3a0316380864084a963a4a083a831
private theorem box13302_8_gram8_checked : box13302_8_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_8_gram8_run (by decide +kernel)

private def box13302_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram7_right.bind (run row13302Orientation.signs 10 0x8065506260528620604350626340604363a0a031))).map Grid.toRows)
private def box13302_8_gram9_run0 : Option (Grid 12) := box13302_8_gram9_run0Rows.map Grid.ofRows
private theorem box13302_8_gram9_run0_eq : (box13302_8_gram7_right.bind (run row13302Orientation.signs 10 0x8065506260528620604350626340604363a0a031)) = box13302_8_gram9_run0 := by decide +kernel

private theorem box13302_8_gram9_run : box13302_8_gram7_right.bind (run row13302Orientation.signs 10 0x8065506260528620604350626340604363a0a031) = box13302_8_gram9_run0 :=
  box13302_8_gram9_run0_eq

def box13302_8_gram9 : Tree 12 := .close 10 0x8065506260528620604350626340604363a0a031
private theorem box13302_8_gram9_checked : box13302_8_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram9_run (by decide +kernel)

def box13302_8_gram7 : Tree 12 := .split 2 0x63a44031 3 10 (-91561698861648) box13302_8_gram8 box13302_8_gram9
private theorem box13302_8_gram7_checked : box13302_8_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_8_gram7_run box13302_8_gram7_left_eq box13302_8_gram7_right_eq box13302_8_gram8_checked box13302_8_gram9_checked

private def box13302_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031))).map Grid.toRows)
private def box13302_8_gram10_run0 : Option (Grid 12) := box13302_8_gram10_run0Rows.map Grid.ofRows
private theorem box13302_8_gram10_run0_eq : (box13302_8_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031)) = box13302_8_gram10_run0 := by decide +kernel

private theorem box13302_8_gram10_run : box13302_8_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031) = box13302_8_gram10_run0 :=
  box13302_8_gram10_run0_eq

def box13302_8_gram10 : Tree 12 := .close 6 0x604363808640634063a44031
private theorem box13302_8_gram10_checked : box13302_8_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram10_run (by decide +kernel)

def box13302_8_gram6 : Tree 12 := .split 1 0xa083 3 4 (64183298507282) box13302_8_gram7 box13302_8_gram10
private theorem box13302_8_gram6_checked : box13302_8_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_8_gram6_run box13302_8_gram6_left_eq box13302_8_gram6_right_eq box13302_8_gram7_checked box13302_8_gram10_checked

private theorem box13302_8_gram11_run : box13302_8_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_8_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_8_gram5_right

private def box13302_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram5_right 0 0 3 4 (64183298507282) false).map Grid.toRows)
private def box13302_8_gram11_left : Option (Grid 12) := box13302_8_gram11_leftRows.map Grid.ofRows
private theorem box13302_8_gram11_left_eq : splitChild? row13302Orientation.signs box13302_8_gram5_right 0 0 3 4 (64183298507282) false = box13302_8_gram11_left := by decide +kernel

private def box13302_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram5_right 0 0 3 4 (64183298507282) true).map Grid.toRows)
private def box13302_8_gram11_right : Option (Grid 12) := box13302_8_gram11_rightRows.map Grid.ofRows
private theorem box13302_8_gram11_right_eq : splitChild? row13302Orientation.signs box13302_8_gram5_right 0 0 3 4 (64183298507282) true = box13302_8_gram11_right := by decide +kernel

private def box13302_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram11_left.bind (run row13302Orientation.signs 2 0xa5434031))).map Grid.toRows)
private def box13302_8_gram12_run0 : Option (Grid 12) := box13302_8_gram12_run0Rows.map Grid.ofRows
private theorem box13302_8_gram12_run0_eq : (box13302_8_gram11_left.bind (run row13302Orientation.signs 2 0xa5434031)) = box13302_8_gram12_run0 := by decide +kernel

private theorem box13302_8_gram12_run : box13302_8_gram11_left.bind (run row13302Orientation.signs 2 0xa5434031) = box13302_8_gram12_run0 :=
  box13302_8_gram12_run0_eq

private def box13302_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram12_run0 0 0 3 10 (-45341255885944) false).map Grid.toRows)
private def box13302_8_gram12_left : Option (Grid 12) := box13302_8_gram12_leftRows.map Grid.ofRows
private theorem box13302_8_gram12_left_eq : splitChild? row13302Orientation.signs box13302_8_gram12_run0 0 0 3 10 (-45341255885944) false = box13302_8_gram12_left := by decide +kernel

private def box13302_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_8_gram12_run0 0 0 3 10 (-45341255885944) true).map Grid.toRows)
private def box13302_8_gram12_right : Option (Grid 12) := box13302_8_gram12_rightRows.map Grid.ofRows
private theorem box13302_8_gram12_right_eq : splitChild? row13302Orientation.signs box13302_8_gram12_run0 0 0 3 10 (-45341255885944) true = box13302_8_gram12_right := by decide +kernel

private def box13302_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram12_left.bind (run row13302Orientation.signs 26 0x61306320631060855062605286206120608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543))).map Grid.toRows)
private def box13302_8_gram13_run0 : Option (Grid 12) := box13302_8_gram13_run0Rows.map Grid.ofRows
private theorem box13302_8_gram13_run0_eq : (box13302_8_gram12_left.bind (run row13302Orientation.signs 26 0x61306320631060855062605286206120608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543)) = box13302_8_gram13_run0 := by decide +kernel

private theorem box13302_8_gram13_run : box13302_8_gram12_left.bind (run row13302Orientation.signs 26 0x61306320631060855062605286206120608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543) = box13302_8_gram13_run0 :=
  box13302_8_gram13_run0_eq

def box13302_8_gram13 : Tree 12 := .close 26 0x61306320631060855062605286206120608521a35062605232a0864050a6a2656043a562605263a0a23050a6a03163a4a083a543
private theorem box13302_8_gram13_checked : box13302_8_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_8_gram13_run (by decide +kernel)

private def box13302_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram12_right.bind (run row13302Orientation.signs 26 0x219492a342a3928332a1a2312130321092a6a26596a321a3a56232a06340a2659143a562605263a0a23050a693a440a3a043a031))).map Grid.toRows)
private def box13302_8_gram14_run0 : Option (Grid 12) := box13302_8_gram14_run0Rows.map Grid.ofRows
private theorem box13302_8_gram14_run0_eq : (box13302_8_gram12_right.bind (run row13302Orientation.signs 26 0x219492a342a3928332a1a2312130321092a6a26596a321a3a56232a06340a2659143a562605263a0a23050a693a440a3a043a031)) = box13302_8_gram14_run0 := by decide +kernel

private theorem box13302_8_gram14_run : box13302_8_gram12_right.bind (run row13302Orientation.signs 26 0x219492a342a3928332a1a2312130321092a6a26596a321a3a56232a06340a2659143a562605263a0a23050a693a440a3a043a031) = box13302_8_gram14_run0 :=
  box13302_8_gram14_run0_eq

def box13302_8_gram14 : Tree 12 := .close 26 0x219492a342a3928332a1a2312130321092a6a26596a321a3a56232a06340a2659143a562605263a0a23050a693a440a3a043a031
private theorem box13302_8_gram14_checked : box13302_8_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram14_run (by decide +kernel)

def box13302_8_gram12 : Tree 12 := .split 2 0xa5434031 3 10 (-45341255885944) box13302_8_gram13 box13302_8_gram14
private theorem box13302_8_gram12_checked : box13302_8_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_8_gram12_run box13302_8_gram12_left_eq box13302_8_gram12_right_eq box13302_8_gram13_checked box13302_8_gram14_checked

private def box13302_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram11_right.bind (run row13302Orientation.signs 14 0x324142802130842084a94285a89454b0324084204210b064b0434031))).map Grid.toRows)
private def box13302_8_gram15_run0 : Option (Grid 12) := box13302_8_gram15_run0Rows.map Grid.ofRows
private theorem box13302_8_gram15_run0_eq : (box13302_8_gram11_right.bind (run row13302Orientation.signs 14 0x324142802130842084a94285a89454b0324084204210b064b0434031)) = box13302_8_gram15_run0 := by decide +kernel

private theorem box13302_8_gram15_run : box13302_8_gram11_right.bind (run row13302Orientation.signs 14 0x324142802130842084a94285a89454b0324084204210b064b0434031) = box13302_8_gram15_run0 :=
  box13302_8_gram15_run0_eq

def box13302_8_gram15 : Tree 12 := .close 14 0x324142802130842084a94285a89454b0324084204210b064b0434031
private theorem box13302_8_gram15_checked : box13302_8_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram15_run (by decide +kernel)

def box13302_8_gram11 : Tree 12 := .split 0 0x0 3 4 (64183298507282) box13302_8_gram12 box13302_8_gram15
private theorem box13302_8_gram11_checked : box13302_8_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_8_gram11_run box13302_8_gram11_left_eq box13302_8_gram11_right_eq box13302_8_gram12_checked box13302_8_gram15_checked

def box13302_8_gram5 : Tree 12 := .split 0 0x0 3 10 (-68451477373796) box13302_8_gram6 box13302_8_gram11
private theorem box13302_8_gram5_checked : box13302_8_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_8_gram5_run box13302_8_gram5_left_eq box13302_8_gram5_right_eq box13302_8_gram6_checked box13302_8_gram11_checked

private def box13302_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_8_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_8_gram16_run0 : Option (Grid 12) := box13302_8_gram16_run0Rows.map Grid.ofRows
private theorem box13302_8_gram16_run0_eq : (box13302_8_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_8_gram16_run0 := by decide +kernel

private theorem box13302_8_gram16_run : box13302_8_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_8_gram16_run0 :=
  box13302_8_gram16_run0_eq

def box13302_8_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_8_gram16_checked : box13302_8_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_8_gram16_run (by decide +kernel)

def box13302_8_gram4 : Tree 12 := .split 0 0x0 3 4 (106135562616473) box13302_8_gram5 box13302_8_gram16
private theorem box13302_8_gram4_checked : box13302_8_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_8_gram4_run box13302_8_gram4_left_eq box13302_8_gram4_right_eq box13302_8_gram5_checked box13302_8_gram16_checked

def box13302_8_gram0 : Tree 12 := .split 13 0x605221303210506260522130321084a9428561a4a08350622130 3 10 (-114671920349500) box13302_8_gram1 box13302_8_gram4
private theorem box13302_8_gram0_checked : box13302_8_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_8_start = true :=
  Tree.checkToFrom_split_eq box13302_8_gram0_run box13302_8_gram0_left_eq box13302_8_gram0_right_eq box13302_8_gram1_checked box13302_8_gram4_checked

def box13302_8 : CoherenceTree 12 := .box box13302_8_gram0

theorem box13302_8_checked : box13302_8.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13302_8_gram0)
    box13302_8_start_eq box13302_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

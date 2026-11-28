module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11302_15_start : Option (Grid 12) := box11302_15_startRows.map Grid.ofRows
private theorem box11302_15_start_eq : (some (angleStart row11302Pattern row11302Cuts (209329421742506, 209698857649439))) = box11302_15_start := by decide +kernel

private def box11302_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_start.bind (run row11302Orientation.signs 7 0x321084a985b49254654272612140))).map Grid.toRows)
private def box11302_15_gram0_run0 : Option (Grid 12) := box11302_15_gram0_run0Rows.map Grid.ofRows
private theorem box11302_15_gram0_run0_eq : (box11302_15_start.bind (run row11302Orientation.signs 7 0x321084a985b49254654272612140)) = box11302_15_gram0_run0 := by decide +kernel

private theorem box11302_15_gram0_run : box11302_15_start.bind (run row11302Orientation.signs 7 0x321084a985b49254654272612140) = box11302_15_gram0_run0 :=
  box11302_15_gram0_run0_eq

private def box11302_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram0_run0 0 0 3 6 (111841699595311) false).map Grid.toRows)
private def box11302_15_gram0_left : Option (Grid 12) := box11302_15_gram0_leftRows.map Grid.ofRows
private theorem box11302_15_gram0_left_eq : splitChild? row11302Orientation.signs box11302_15_gram0_run0 0 0 3 6 (111841699595311) false = box11302_15_gram0_left := by decide +kernel

private def box11302_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram0_run0 0 0 3 6 (111841699595311) true).map Grid.toRows)
private def box11302_15_gram0_right : Option (Grid 12) := box11302_15_gram0_rightRows.map Grid.ofRows
private theorem box11302_15_gram0_right_eq : splitChild? row11302Orientation.signs box11302_15_gram0_run0 0 0 3 6 (111841699595311) true = box11302_15_gram0_right := by decide +kernel

private def box11302_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_15_gram1_run0 : Option (Grid 12) := box11302_15_gram1_run0Rows.map Grid.ofRows
private theorem box11302_15_gram1_run0_eq : (box11302_15_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_15_gram1_run0 := by decide +kernel

private theorem box11302_15_gram1_run : box11302_15_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_15_gram1_run0 :=
  box11302_15_gram1_run0_eq

private def box11302_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram1_run0 0 0 3 4 (106033937051302) false).map Grid.toRows)
private def box11302_15_gram1_left : Option (Grid 12) := box11302_15_gram1_leftRows.map Grid.ofRows
private theorem box11302_15_gram1_left_eq : splitChild? row11302Orientation.signs box11302_15_gram1_run0 0 0 3 4 (106033937051302) false = box11302_15_gram1_left := by decide +kernel

private def box11302_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram1_run0 0 0 3 4 (106033937051302) true).map Grid.toRows)
private def box11302_15_gram1_right : Option (Grid 12) := box11302_15_gram1_rightRows.map Grid.ofRows
private theorem box11302_15_gram1_right_eq : splitChild? row11302Orientation.signs box11302_15_gram1_run0 0 0 3 4 (106033937051302) true = box11302_15_gram1_right := by decide +kernel

private def box11302_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram1_left.bind (run row11302Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11302_15_gram2_run0 : Option (Grid 12) := box11302_15_gram2_run0Rows.map Grid.ofRows
private theorem box11302_15_gram2_run0_eq : (box11302_15_gram1_left.bind (run row11302Orientation.signs 3 0x321021404031)) = box11302_15_gram2_run0 := by decide +kernel

private theorem box11302_15_gram2_run : box11302_15_gram1_left.bind (run row11302Orientation.signs 3 0x321021404031) = box11302_15_gram2_run0 :=
  box11302_15_gram2_run0_eq

private def box11302_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram2_run0 0 0 3 6 (70859035774456) false).map Grid.toRows)
private def box11302_15_gram2_left : Option (Grid 12) := box11302_15_gram2_leftRows.map Grid.ofRows
private theorem box11302_15_gram2_left_eq : splitChild? row11302Orientation.signs box11302_15_gram2_run0 0 0 3 6 (70859035774456) false = box11302_15_gram2_left := by decide +kernel

private def box11302_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram2_run0 0 0 3 6 (70859035774456) true).map Grid.toRows)
private def box11302_15_gram2_right : Option (Grid 12) := box11302_15_gram2_rightRows.map Grid.ofRows
private theorem box11302_15_gram2_right_eq : splitChild? row11302Orientation.signs box11302_15_gram2_run0 0 0 3 6 (70859035774456) true = box11302_15_gram2_right := by decide +kernel

private def box11302_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram2_left.bind (run row11302Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11302_15_gram3_run0 : Option (Grid 12) := box11302_15_gram3_run0Rows.map Grid.ofRows
private theorem box11302_15_gram3_run0_eq : (box11302_15_gram2_left.bind (run row11302Orientation.signs 1 0x8163)) = box11302_15_gram3_run0 := by decide +kernel

private theorem box11302_15_gram3_run : box11302_15_gram2_left.bind (run row11302Orientation.signs 1 0x8163) = box11302_15_gram3_run0 :=
  box11302_15_gram3_run0_eq

private def box11302_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram3_run0 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11302_15_gram3_left : Option (Grid 12) := box11302_15_gram3_leftRows.map Grid.ofRows
private theorem box11302_15_gram3_left_eq : splitChild? row11302Orientation.signs box11302_15_gram3_run0 0 0 3 4 (67955154502452) false = box11302_15_gram3_left := by decide +kernel

private def box11302_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram3_run0 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11302_15_gram3_right : Option (Grid 12) := box11302_15_gram3_rightRows.map Grid.ofRows
private theorem box11302_15_gram3_right_eq : splitChild? row11302Orientation.signs box11302_15_gram3_run0 0 0 3 4 (67955154502452) true = box11302_15_gram3_right := by decide +kernel

private def box11302_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram3_left.bind (run row11302Orientation.signs 32 0x81648453815386438143845243525342514254326132826132612130321053983254854282618241213053983254854353423210539882958543214053989364534284314031))).map Grid.toRows)
private def box11302_15_gram4_run0 : Option (Grid 12) := box11302_15_gram4_run0Rows.map Grid.ofRows
private theorem box11302_15_gram4_run0_eq : (box11302_15_gram3_left.bind (run row11302Orientation.signs 32 0x81648453815386438143845243525342514254326132826132612130321053983254854282618241213053983254854353423210539882958543214053989364534284314031)) = box11302_15_gram4_run0 := by decide +kernel

private def box11302_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram4_run0.bind (run row11302Orientation.signs 3 0x816484538153))).map Grid.toRows)
private def box11302_15_gram4_run32 : Option (Grid 12) := box11302_15_gram4_run32Rows.map Grid.ofRows
private theorem box11302_15_gram4_run32_eq : (box11302_15_gram4_run0.bind (run row11302Orientation.signs 3 0x816484538153)) = box11302_15_gram4_run32 := by decide +kernel

private theorem box11302_15_gram4_run : box11302_15_gram3_left.bind (run row11302Orientation.signs 35 0x81648453815386438143845243525342514254326132826132612130321053983254854282618241213053983254854353423210539882958543214053989364534284314031) = box11302_15_gram4_run32 :=
  run_from_eq row11302Orientation.signs 32 3 0x81648453815386438143845243525342514254326132826132612130321053983254854282618241213053983254854353423210539882958543214053989364534284314031 box11302_15_gram4_run0_eq (box11302_15_gram4_run32_eq)

def box11302_15_gram4 : Tree 12 := .close 35 0x81648453815386438143845243525342514254326132826132612130321053983254854282618241213053983254854353423210539882958543214053989364534284314031
private theorem box11302_15_gram4_checked : box11302_15_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_15_gram4_run (by decide +kernel)

private def box11302_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram3_right.bind (run row11302Orientation.signs 9 0x543053989384845085405340936450424031))).map Grid.toRows)
private def box11302_15_gram5_run0 : Option (Grid 12) := box11302_15_gram5_run0Rows.map Grid.ofRows
private theorem box11302_15_gram5_run0_eq : (box11302_15_gram3_right.bind (run row11302Orientation.signs 9 0x543053989384845085405340936450424031)) = box11302_15_gram5_run0 := by decide +kernel

private theorem box11302_15_gram5_run : box11302_15_gram3_right.bind (run row11302Orientation.signs 9 0x543053989384845085405340936450424031) = box11302_15_gram5_run0 :=
  box11302_15_gram5_run0_eq

def box11302_15_gram5 : Tree 12 := .close 9 0x543053989384845085405340936450424031
private theorem box11302_15_gram5_checked : box11302_15_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram5_run (by decide +kernel)

def box11302_15_gram3 : Tree 12 := .split 1 0x8163 3 4 (67955154502452) box11302_15_gram4 box11302_15_gram5
private theorem box11302_15_gram3_checked : box11302_15_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram3_run box11302_15_gram3_left_eq box11302_15_gram3_right_eq box11302_15_gram4_checked box11302_15_gram5_checked

private theorem box11302_15_gram6_run : box11302_15_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_15_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_15_gram2_right

private def box11302_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram2_right 0 0 3 4 (67955154502452) false).map Grid.toRows)
private def box11302_15_gram6_left : Option (Grid 12) := box11302_15_gram6_leftRows.map Grid.ofRows
private theorem box11302_15_gram6_left_eq : splitChild? row11302Orientation.signs box11302_15_gram2_right 0 0 3 4 (67955154502452) false = box11302_15_gram6_left := by decide +kernel

private def box11302_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram2_right 0 0 3 4 (67955154502452) true).map Grid.toRows)
private def box11302_15_gram6_right : Option (Grid 12) := box11302_15_gram6_rightRows.map Grid.ofRows
private theorem box11302_15_gram6_right_eq : splitChild? row11302Orientation.signs box11302_15_gram2_right 0 0 3 4 (67955154502452) true = box11302_15_gram6_right := by decide +kernel

private def box11302_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031))).map Grid.toRows)
private def box11302_15_gram7_run0 : Option (Grid 12) := box11302_15_gram7_run0Rows.map Grid.ofRows
private theorem box11302_15_gram7_run0_eq : (box11302_15_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031)) = box11302_15_gram7_run0 := by decide +kernel

private theorem box11302_15_gram7_run : box11302_15_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031) = box11302_15_gram7_run0 :=
  box11302_15_gram7_run0_eq

private def box11302_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram7_run0 0 0 3 6 (91350367684883) false).map Grid.toRows)
private def box11302_15_gram7_left : Option (Grid 12) := box11302_15_gram7_leftRows.map Grid.ofRows
private theorem box11302_15_gram7_left_eq : splitChild? row11302Orientation.signs box11302_15_gram7_run0 0 0 3 6 (91350367684883) false = box11302_15_gram7_left := by decide +kernel

private def box11302_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram7_run0 0 0 3 6 (91350367684883) true).map Grid.toRows)
private def box11302_15_gram7_right : Option (Grid 12) := box11302_15_gram7_rightRows.map Grid.ofRows
private theorem box11302_15_gram7_right_eq : splitChild? row11302Orientation.signs box11302_15_gram7_run0 0 0 3 6 (91350367684883) true = box11302_15_gram7_right := by decide +kernel

private def box11302_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram7_left.bind (run row11302Orientation.signs 31 0x3254213032105398325453428540506221303210325465432130321053983254534285405062213032106543539885402130325484315398936481636031))).map Grid.toRows)
private def box11302_15_gram8_run0 : Option (Grid 12) := box11302_15_gram8_run0Rows.map Grid.ofRows
private theorem box11302_15_gram8_run0_eq : (box11302_15_gram7_left.bind (run row11302Orientation.signs 31 0x3254213032105398325453428540506221303210325465432130321053983254534285405062213032106543539885402130325484315398936481636031)) = box11302_15_gram8_run0 := by decide +kernel

private theorem box11302_15_gram8_run : box11302_15_gram7_left.bind (run row11302Orientation.signs 31 0x3254213032105398325453428540506221303210325465432130321053983254534285405062213032106543539885402130325484315398936481636031) = box11302_15_gram8_run0 :=
  box11302_15_gram8_run0_eq

private def box11302_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram8_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11302_15_gram8_left : Option (Grid 12) := box11302_15_gram8_leftRows.map Grid.ofRows
private theorem box11302_15_gram8_left_eq : splitChild? row11302Orientation.signs box11302_15_gram8_run0 0 0 3 4 (48915763228027) false = box11302_15_gram8_left := by decide +kernel

private def box11302_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram8_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11302_15_gram8_right : Option (Grid 12) := box11302_15_gram8_rightRows.map Grid.ofRows
private theorem box11302_15_gram8_right_eq : splitChild? row11302Orientation.signs box11302_15_gram8_run0 0 0 3 4 (48915763228027) true = box11302_15_gram8_right := by decide +kernel

private def box11302_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram8_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210))).map Grid.toRows)
private def box11302_15_gram9_run0 : Option (Grid 12) := box11302_15_gram9_run0Rows.map Grid.ofRows
private theorem box11302_15_gram9_run0_eq : (box11302_15_gram8_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210)) = box11302_15_gram9_run0 := by decide +kernel

private theorem box11302_15_gram9_run : box11302_15_gram8_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210) = box11302_15_gram9_run0 :=
  box11302_15_gram9_run0_eq

def box11302_15_gram9 : Tree 12 := .close 9 0x543232105398936432548543843121303210
private theorem box11302_15_gram9_checked : box11302_15_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11302_15_gram9_run (by decide +kernel)

private def box11302_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram8_right.bind (run row11302Orientation.signs 5 0x40535342504232414031))).map Grid.toRows)
private def box11302_15_gram10_run0 : Option (Grid 12) := box11302_15_gram10_run0Rows.map Grid.ofRows
private theorem box11302_15_gram10_run0_eq : (box11302_15_gram8_right.bind (run row11302Orientation.signs 5 0x40535342504232414031)) = box11302_15_gram10_run0 := by decide +kernel

private theorem box11302_15_gram10_run : box11302_15_gram8_right.bind (run row11302Orientation.signs 5 0x40535342504232414031) = box11302_15_gram10_run0 :=
  box11302_15_gram10_run0_eq

def box11302_15_gram10 : Tree 12 := .close 5 0x40535342504232414031
private theorem box11302_15_gram10_checked : box11302_15_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram10_run (by decide +kernel)

def box11302_15_gram8 : Tree 12 := .split 31 0x3254213032105398325453428540506221303210325465432130321053983254534285405062213032106543539885402130325484315398936481636031 3 4 (48915763228027) box11302_15_gram9 box11302_15_gram10
private theorem box11302_15_gram8_checked : box11302_15_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram8_run box11302_15_gram8_left_eq box11302_15_gram8_right_eq box11302_15_gram9_checked box11302_15_gram10_checked

private theorem box11302_15_gram11_run : box11302_15_gram7_right.bind (run row11302Orientation.signs 0 0x0) = box11302_15_gram7_right :=
  run_from_zero row11302Orientation.signs 0 box11302_15_gram7_right

private def box11302_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram7_right 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11302_15_gram11_left : Option (Grid 12) := box11302_15_gram11_leftRows.map Grid.ofRows
private theorem box11302_15_gram11_left_eq : splitChild? row11302Orientation.signs box11302_15_gram7_right 0 0 3 4 (48915763228027) false = box11302_15_gram11_left := by decide +kernel

private def box11302_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram7_right 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11302_15_gram11_right : Option (Grid 12) := box11302_15_gram11_rightRows.map Grid.ofRows
private theorem box11302_15_gram11_right_eq : splitChild? row11302Orientation.signs box11302_15_gram7_right 0 0 3 4 (48915763228027) true = box11302_15_gram11_right := by decide +kernel

private def box11302_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram11_left.bind (run row11302Orientation.signs 25 0x5432432121303210325442535342543221303210539832548543213032105398325484938543214053989364534284314031))).map Grid.toRows)
private def box11302_15_gram12_run0 : Option (Grid 12) := box11302_15_gram12_run0Rows.map Grid.ofRows
private theorem box11302_15_gram12_run0_eq : (box11302_15_gram11_left.bind (run row11302Orientation.signs 25 0x5432432121303210325442535342543221303210539832548543213032105398325484938543214053989364534284314031)) = box11302_15_gram12_run0 := by decide +kernel

private theorem box11302_15_gram12_run : box11302_15_gram11_left.bind (run row11302Orientation.signs 25 0x5432432121303210325442535342543221303210539832548543213032105398325484938543214053989364534284314031) = box11302_15_gram12_run0 :=
  box11302_15_gram12_run0_eq

def box11302_15_gram12 : Tree 12 := .close 25 0x5432432121303210325442535342543221303210539832548543213032105398325484938543214053989364534284314031
private theorem box11302_15_gram12_checked : box11302_15_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11302_15_gram12_run (by decide +kernel)

private def box11302_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram11_right.bind (run row11302Orientation.signs 7 0x5432324054305398936450424031))).map Grid.toRows)
private def box11302_15_gram13_run0 : Option (Grid 12) := box11302_15_gram13_run0Rows.map Grid.ofRows
private theorem box11302_15_gram13_run0_eq : (box11302_15_gram11_right.bind (run row11302Orientation.signs 7 0x5432324054305398936450424031)) = box11302_15_gram13_run0 := by decide +kernel

private theorem box11302_15_gram13_run : box11302_15_gram11_right.bind (run row11302Orientation.signs 7 0x5432324054305398936450424031) = box11302_15_gram13_run0 :=
  box11302_15_gram13_run0_eq

def box11302_15_gram13 : Tree 12 := .close 7 0x5432324054305398936450424031
private theorem box11302_15_gram13_checked : box11302_15_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram13_run (by decide +kernel)

def box11302_15_gram11 : Tree 12 := .split 0 0x0 3 4 (48915763228027) box11302_15_gram12 box11302_15_gram13
private theorem box11302_15_gram11_checked : box11302_15_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_15_gram11_run box11302_15_gram11_left_eq box11302_15_gram11_right_eq box11302_15_gram12_checked box11302_15_gram13_checked

def box11302_15_gram7 : Tree 12 := .split 6 0x534232108540214050424031 3 6 (91350367684883) box11302_15_gram8 box11302_15_gram11
private theorem box11302_15_gram7_checked : box11302_15_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram7_run box11302_15_gram7_left_eq box11302_15_gram7_right_eq box11302_15_gram8_checked box11302_15_gram11_checked

private def box11302_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram6_right.bind (run row11302Orientation.signs 21 0x206460824082806260428432603242808450854082408230829542639243845085403240936450424031))).map Grid.toRows)
private def box11302_15_gram14_run0 : Option (Grid 12) := box11302_15_gram14_run0Rows.map Grid.ofRows
private theorem box11302_15_gram14_run0_eq : (box11302_15_gram6_right.bind (run row11302Orientation.signs 21 0x206460824082806260428432603242808450854082408230829542639243845085403240936450424031)) = box11302_15_gram14_run0 := by decide +kernel

private theorem box11302_15_gram14_run : box11302_15_gram6_right.bind (run row11302Orientation.signs 21 0x206460824082806260428432603242808450854082408230829542639243845085403240936450424031) = box11302_15_gram14_run0 :=
  box11302_15_gram14_run0_eq

def box11302_15_gram14 : Tree 12 := .close 21 0x206460824082806260428432603242808450854082408230829542639243845085403240936450424031
private theorem box11302_15_gram14_checked : box11302_15_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram14_run (by decide +kernel)

def box11302_15_gram6 : Tree 12 := .split 0 0x0 3 4 (67955154502452) box11302_15_gram7 box11302_15_gram14
private theorem box11302_15_gram6_checked : box11302_15_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_15_gram6_run box11302_15_gram6_left_eq box11302_15_gram6_right_eq box11302_15_gram7_checked box11302_15_gram14_checked

def box11302_15_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (70859035774456) box11302_15_gram3 box11302_15_gram6
private theorem box11302_15_gram2_checked : box11302_15_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram2_run box11302_15_gram2_left_eq box11302_15_gram2_right_eq box11302_15_gram3_checked box11302_15_gram6_checked

private def box11302_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_15_gram15_run0 : Option (Grid 12) := box11302_15_gram15_run0Rows.map Grid.ofRows
private theorem box11302_15_gram15_run0_eq : (box11302_15_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_15_gram15_run0 := by decide +kernel

private theorem box11302_15_gram15_run : box11302_15_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_15_gram15_run0 :=
  box11302_15_gram15_run0_eq

def box11302_15_gram15 : Tree 12 := .close 1 0x3041
private theorem box11302_15_gram15_checked : box11302_15_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram15_run (by decide +kernel)

def box11302_15_gram1 : Tree 12 := .split 1 0x5362 3 4 (106033937051302) box11302_15_gram2 box11302_15_gram15
private theorem box11302_15_gram1_checked : box11302_15_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram1_run box11302_15_gram1_left_eq box11302_15_gram1_right_eq box11302_15_gram2_checked box11302_15_gram15_checked

private def box11302_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram0_right.bind (run row11302Orientation.signs 2 0x53626394))).map Grid.toRows)
private def box11302_15_gram16_run0 : Option (Grid 12) := box11302_15_gram16_run0Rows.map Grid.ofRows
private theorem box11302_15_gram16_run0_eq : (box11302_15_gram0_right.bind (run row11302Orientation.signs 2 0x53626394)) = box11302_15_gram16_run0 := by decide +kernel

private theorem box11302_15_gram16_run : box11302_15_gram0_right.bind (run row11302Orientation.signs 2 0x53626394) = box11302_15_gram16_run0 :=
  box11302_15_gram16_run0_eq

private def box11302_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram16_run0 0 0 3 4 (73307802693224) false).map Grid.toRows)
private def box11302_15_gram16_left : Option (Grid 12) := box11302_15_gram16_leftRows.map Grid.ofRows
private theorem box11302_15_gram16_left_eq : splitChild? row11302Orientation.signs box11302_15_gram16_run0 0 0 3 4 (73307802693224) false = box11302_15_gram16_left := by decide +kernel

private def box11302_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram16_run0 0 0 3 4 (73307802693224) true).map Grid.toRows)
private def box11302_15_gram16_right : Option (Grid 12) := box11302_15_gram16_rightRows.map Grid.ofRows
private theorem box11302_15_gram16_right_eq : splitChild? row11302Orientation.signs box11302_15_gram16_run0 0 0 3 4 (73307802693224) true = box11302_15_gram16_right := by decide +kernel

private def box11302_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram16_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11302_15_gram17_run0 : Option (Grid 12) := box11302_15_gram17_run0Rows.map Grid.ofRows
private theorem box11302_15_gram17_run0_eq : (box11302_15_gram16_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264)) = box11302_15_gram17_run0 := by decide +kernel

private theorem box11302_15_gram17_run : box11302_15_gram16_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264) = box11302_15_gram17_run0 :=
  box11302_15_gram17_run0_eq

private def box11302_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram17_run0 0 0 3 6 (135330170433235) false).map Grid.toRows)
private def box11302_15_gram17_left : Option (Grid 12) := box11302_15_gram17_leftRows.map Grid.ofRows
private theorem box11302_15_gram17_left_eq : splitChild? row11302Orientation.signs box11302_15_gram17_run0 0 0 3 6 (135330170433235) false = box11302_15_gram17_left := by decide +kernel

private def box11302_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram17_run0 0 0 3 6 (135330170433235) true).map Grid.toRows)
private def box11302_15_gram17_right : Option (Grid 12) := box11302_15_gram17_rightRows.map Grid.ofRows
private theorem box11302_15_gram17_right_eq : splitChild? row11302Orientation.signs box11302_15_gram17_run0 0 0 3 6 (135330170433235) true = box11302_15_gram17_right := by decide +kernel

private def box11302_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram17_left.bind (run row11302Orientation.signs 4 0xa073726370636031))).map Grid.toRows)
private def box11302_15_gram18_run0 : Option (Grid 12) := box11302_15_gram18_run0Rows.map Grid.ofRows
private theorem box11302_15_gram18_run0_eq : (box11302_15_gram17_left.bind (run row11302Orientation.signs 4 0xa073726370636031)) = box11302_15_gram18_run0 := by decide +kernel

private theorem box11302_15_gram18_run : box11302_15_gram17_left.bind (run row11302Orientation.signs 4 0xa073726370636031) = box11302_15_gram18_run0 :=
  box11302_15_gram18_run0_eq

private def box11302_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram18_run0 0 0 3 4 (51592087323413) false).map Grid.toRows)
private def box11302_15_gram18_left : Option (Grid 12) := box11302_15_gram18_leftRows.map Grid.ofRows
private theorem box11302_15_gram18_left_eq : splitChild? row11302Orientation.signs box11302_15_gram18_run0 0 0 3 4 (51592087323413) false = box11302_15_gram18_left := by decide +kernel

private def box11302_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram18_run0 0 0 3 4 (51592087323413) true).map Grid.toRows)
private def box11302_15_gram18_right : Option (Grid 12) := box11302_15_gram18_rightRows.map Grid.ofRows
private theorem box11302_15_gram18_right_eq : splitChild? row11302Orientation.signs box11302_15_gram18_run0 0 0 3 4 (51592087323413) true = box11302_15_gram18_right := by decide +kernel

private def box11302_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram18_left.bind (run row11302Orientation.signs 9 0x321075628540213093643264504284314031))).map Grid.toRows)
private def box11302_15_gram19_run0 : Option (Grid 12) := box11302_15_gram19_run0Rows.map Grid.ofRows
private theorem box11302_15_gram19_run0_eq : (box11302_15_gram18_left.bind (run row11302Orientation.signs 9 0x321075628540213093643264504284314031)) = box11302_15_gram19_run0 := by decide +kernel

private theorem box11302_15_gram19_run : box11302_15_gram18_left.bind (run row11302Orientation.signs 9 0x321075628540213093643264504284314031) = box11302_15_gram19_run0 :=
  box11302_15_gram19_run0_eq

private def box11302_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram19_run0 0 0 3 6 (123585935014273) false).map Grid.toRows)
private def box11302_15_gram19_left : Option (Grid 12) := box11302_15_gram19_leftRows.map Grid.ofRows
private theorem box11302_15_gram19_left_eq : splitChild? row11302Orientation.signs box11302_15_gram19_run0 0 0 3 6 (123585935014273) false = box11302_15_gram19_left := by decide +kernel

private def box11302_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram19_run0 0 0 3 6 (123585935014273) true).map Grid.toRows)
private def box11302_15_gram19_right : Option (Grid 12) := box11302_15_gram19_rightRows.map Grid.ofRows
private theorem box11302_15_gram19_right_eq : splitChild? row11302Orientation.signs box11302_15_gram19_run0 0 0 3 6 (123585935014273) true = box11302_15_gram19_right := by decide +kernel

private def box11302_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram19_left.bind (run row11302Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box11302_15_gram20_run0 : Option (Grid 12) := box11302_15_gram20_run0Rows.map Grid.ofRows
private theorem box11302_15_gram20_run0_eq : (box11302_15_gram19_left.bind (run row11302Orientation.signs 4 0x3210213032102130)) = box11302_15_gram20_run0 := by decide +kernel

private theorem box11302_15_gram20_run : box11302_15_gram19_left.bind (run row11302Orientation.signs 4 0x3210213032102130) = box11302_15_gram20_run0 :=
  box11302_15_gram20_run0_eq

private def box11302_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram20_run0 0 0 3 4 (40734229638507) false).map Grid.toRows)
private def box11302_15_gram20_left : Option (Grid 12) := box11302_15_gram20_leftRows.map Grid.ofRows
private theorem box11302_15_gram20_left_eq : splitChild? row11302Orientation.signs box11302_15_gram20_run0 0 0 3 4 (40734229638507) false = box11302_15_gram20_left := by decide +kernel

private def box11302_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram20_run0 0 0 3 4 (40734229638507) true).map Grid.toRows)
private def box11302_15_gram20_right : Option (Grid 12) := box11302_15_gram20_rightRows.map Grid.ofRows
private theorem box11302_15_gram20_right_eq : splitChild? row11302Orientation.signs box11302_15_gram20_run0 0 0 3 4 (40734229638507) true = box11302_15_gram20_right := by decide +kernel

private def box11302_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram20_left.bind (run row11302Orientation.signs 8 0x31203254549353989364854353428431))).map Grid.toRows)
private def box11302_15_gram21_run0 : Option (Grid 12) := box11302_15_gram21_run0Rows.map Grid.ofRows
private theorem box11302_15_gram21_run0_eq : (box11302_15_gram20_left.bind (run row11302Orientation.signs 8 0x31203254549353989364854353428431)) = box11302_15_gram21_run0 := by decide +kernel

private theorem box11302_15_gram21_run : box11302_15_gram20_left.bind (run row11302Orientation.signs 8 0x31203254549353989364854353428431) = box11302_15_gram21_run0 :=
  box11302_15_gram21_run0_eq

def box11302_15_gram21 : Tree 12 := .close 8 0x31203254549353989364854353428431
private theorem box11302_15_gram21_checked : box11302_15_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11302_15_gram21_run (by decide +kernel)

private def box11302_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram20_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_15_gram22_run0 : Option (Grid 12) := box11302_15_gram22_run0Rows.map Grid.ofRows
private theorem box11302_15_gram22_run0_eq : (box11302_15_gram20_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_15_gram22_run0 := by decide +kernel

private theorem box11302_15_gram22_run : box11302_15_gram20_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_15_gram22_run0 :=
  box11302_15_gram22_run0_eq

def box11302_15_gram22 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_15_gram22_checked : box11302_15_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram22_run (by decide +kernel)

def box11302_15_gram20 : Tree 12 := .split 4 0x3210213032102130 3 4 (40734229638507) box11302_15_gram21 box11302_15_gram22
private theorem box11302_15_gram20_checked : box11302_15_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram20_run box11302_15_gram20_left_eq box11302_15_gram20_right_eq box11302_15_gram21_checked box11302_15_gram22_checked

private def box11302_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram19_right.bind (run row11302Orientation.signs 32 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273726342638063706385436082534284212170873032108295538471837083827372634263806370638543608253428421217087303210829571837083827372634263806370638543608284212170873051203210509882957183708372638063706385436082906253428231842187302130321082958073426370638543608253428421213032108295854353428231842121303210829542638542823121303210829590439062213053989364326470836083876384634263816392433261))).map Grid.toRows)
private def box11302_15_gram23_run0 : Option (Grid 12) := box11302_15_gram23_run0Rows.map Grid.ofRows
private theorem box11302_15_gram23_run0_eq : (box11302_15_gram19_right.bind (run row11302Orientation.signs 32 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273726342638063706385436082534284212170873032108295538471837083827372634263806370638543608253428421217087303210829571837083827372634263806370638543608284212170873051203210509882957183708372638063706385436082906253428231842187302130321082958073426370638543608253428421213032108295854353428231842121303210829542638542823121303210829590439062213053989364326470836083876384634263816392433261)) = box11302_15_gram23_run0 := by decide +kernel

private def box11302_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_run0.bind (run row11302Orientation.signs 32 0xa0978295538482737263426380637063854360825342603284212170326087303210829553847183708382737263426380637063854360825342603284212170326087308630321082955384718370838273726342638063706385436082534284212170326087303210829553847183708382737263426380637063854360825342842121708730321082955384718370838273726342638063706385436082534284212170873032108295718370838273726342638063706385436082842121708730512032105098829571837083726380637063854360829062534282318421873021303210829580734263706385436082))).map Grid.toRows)
private def box11302_15_gram23_run32 : Option (Grid 12) := box11302_15_gram23_run32Rows.map Grid.ofRows
private theorem box11302_15_gram23_run32_eq : (box11302_15_gram23_run0.bind (run row11302Orientation.signs 32 0xa0978295538482737263426380637063854360825342603284212170326087303210829553847183708382737263426380637063854360825342603284212170326087308630321082955384718370838273726342638063706385436082534284212170326087303210829553847183708382737263426380637063854360825342842121708730321082955384718370838273726342638063706385436082534284212170873032108295718370838273726342638063706385436082842121708730512032105098829571837083726380637063854360829062534282318421873021303210829580734263706385436082)) = box11302_15_gram23_run32 := by decide +kernel

private def box11302_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_run32.bind (run row11302Orientation.signs 32 0xa09782955384827372634263806370638543608253426032842121703260873032108295538471837083827372634263806370638543608253426032842121703260873086303210829553847183708382737263426380637063854360825342842121703260873032108295538471837083827372634263806370638543608253428421217087303210829553847183708382737263426380637063854360825342842121708730321082957183708382737263))).map Grid.toRows)
private def box11302_15_gram23_run64 : Option (Grid 12) := box11302_15_gram23_run64Rows.map Grid.ofRows
private theorem box11302_15_gram23_run64_eq : (box11302_15_gram23_run32.bind (run row11302Orientation.signs 32 0xa09782955384827372634263806370638543608253426032842121703260873032108295538471837083827372634263806370638543608253426032842121703260873086303210829553847183708382737263426380637063854360825342842121703260873032108295538471837083827372634263806370638543608253428421217087303210829553847183708382737263426380637063854360825342842121708730321082957183708382737263)) = box11302_15_gram23_run64 := by decide +kernel

private def box11302_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_run64.bind (run row11302Orientation.signs 32 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273))).map Grid.toRows)
private def box11302_15_gram23_run96 : Option (Grid 12) := box11302_15_gram23_run96Rows.map Grid.ofRows
private theorem box11302_15_gram23_run96_eq : (box11302_15_gram23_run64.bind (run row11302Orientation.signs 32 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273)) = box11302_15_gram23_run96 := by decide +kernel

private def box11302_15_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_run96.bind (run row11302Orientation.signs 26 0xa0978295538482737263426380637063854360825342603284212170326087303210829553847183708382737263426380637063))).map Grid.toRows)
private def box11302_15_gram23_run128 : Option (Grid 12) := box11302_15_gram23_run128Rows.map Grid.ofRows
private theorem box11302_15_gram23_run128_eq : (box11302_15_gram23_run96.bind (run row11302Orientation.signs 26 0xa0978295538482737263426380637063854360825342603284212170326087303210829553847183708382737263426380637063)) = box11302_15_gram23_run128 := by decide +kernel

private theorem box11302_15_gram23_run : box11302_15_gram19_right.bind (run row11302Orientation.signs 154 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273726342638063706385436082534284212170873032108295538471837083827372634263806370638543608253428421217087303210829571837083827372634263806370638543608284212170873051203210509882957183708372638063706385436082906253428231842187302130321082958073426370638543608253428421213032108295854353428231842121303210829542638542823121303210829590439062213053989364326470836083876384634263816392433261) = box11302_15_gram23_run128 :=
  run_from_eq row11302Orientation.signs 32 122 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273726342638063706385436082534284212170873032108295538471837083827372634263806370638543608253428421217087303210829571837083827372634263806370638543608284212170873051203210509882957183708372638063706385436082906253428231842187302130321082958073426370638543608253428421213032108295854353428231842121303210829542638542823121303210829590439062213053989364326470836083876384634263816392433261 box11302_15_gram23_run0_eq (run_from_eq row11302Orientation.signs 32 90 0xa0978295538482737263426380637063854360825342603284212170326087303210829553847183708382737263426380637063854360825342603284212170326087308630321082955384718370838273726342638063706385436082534284212170326087303210829553847183708382737263426380637063854360825342842121708730321082955384718370838273726342638063706385436082534284212170873032108295718370838273726342638063706385436082842121708730512032105098829571837083726380637063854360829062534282318421873021303210829580734263706385436082 box11302_15_gram23_run32_eq (run_from_eq row11302Orientation.signs 32 58 0xa09782955384827372634263806370638543608253426032842121703260873032108295538471837083827372634263806370638543608253426032842121703260873086303210829553847183708382737263426380637063854360825342842121703260873032108295538471837083827372634263806370638543608253428421217087303210829553847183708382737263426380637063854360825342842121708730321082957183708382737263 box11302_15_gram23_run64_eq (run_from_eq row11302Orientation.signs 32 26 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273 box11302_15_gram23_run96_eq (box11302_15_gram23_run128_eq))))

private def box11302_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram23_run128 0 0 3 4 (40734229638507) false).map Grid.toRows)
private def box11302_15_gram23_left : Option (Grid 12) := box11302_15_gram23_leftRows.map Grid.ofRows
private theorem box11302_15_gram23_left_eq : splitChild? row11302Orientation.signs box11302_15_gram23_run128 0 0 3 4 (40734229638507) false = box11302_15_gram23_left := by decide +kernel

private def box11302_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_15_gram23_run128 0 0 3 4 (40734229638507) true).map Grid.toRows)
private def box11302_15_gram23_right : Option (Grid 12) := box11302_15_gram23_rightRows.map Grid.ofRows
private theorem box11302_15_gram23_right_eq : splitChild? row11302Orientation.signs box11302_15_gram23_run128 0 0 3 4 (40734229638507) true = box11302_15_gram23_right := by decide +kernel

private def box11302_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_left.bind (run row11302Orientation.signs 32 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b2958295b985b0a453849764936492645493718351837083827374637263426380637063854390436082906253425142743260324031842132608730863021303210))).map Grid.toRows)
private def box11302_15_gram24_run0 : Option (Grid 12) := box11302_15_gram24_run0Rows.map Grid.ofRows
private theorem box11302_15_gram24_run0_eq : (box11302_15_gram23_left.bind (run row11302Orientation.signs 32 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b2958295b985b0a453849764936492645493718351837083827374637263426380637063854390436082906253425142743260324031842132608730863021303210)) = box11302_15_gram24_run0 := by decide +kernel

private def box11302_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram24_run0.bind (run row11302Orientation.signs 32 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b295))).map Grid.toRows)
private def box11302_15_gram24_run32 : Option (Grid 12) := box11302_15_gram24_run32Rows.map Grid.ofRows
private theorem box11302_15_gram24_run32_eq : (box11302_15_gram24_run0.bind (run row11302Orientation.signs 32 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b295)) = box11302_15_gram24_run32 := by decide +kernel

private def box11302_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram24_run32.bind (run row11302Orientation.signs 5 0x87b5b785875385435342))).map Grid.toRows)
private def box11302_15_gram24_run64 : Option (Grid 12) := box11302_15_gram24_run64Rows.map Grid.ofRows
private theorem box11302_15_gram24_run64_eq : (box11302_15_gram24_run32.bind (run row11302Orientation.signs 5 0x87b5b785875385435342)) = box11302_15_gram24_run64 := by decide +kernel

private theorem box11302_15_gram24_run : box11302_15_gram23_left.bind (run row11302Orientation.signs 69 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b2958295b985b0a453849764936492645493718351837083827374637263426380637063854390436082906253425142743260324031842132608730863021303210) = box11302_15_gram24_run64 :=
  run_from_eq row11302Orientation.signs 32 37 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b2958295b985b0a453849764936492645493718351837083827374637263426380637063854390436082906253425142743260324031842132608730863021303210 box11302_15_gram24_run0_eq (run_from_eq row11302Orientation.signs 32 5 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b295 box11302_15_gram24_run32_eq (box11302_15_gram24_run64_eq))

def box11302_15_gram24 : Tree 12 := .close 69 0x87b5b7858753854353427521842187302130321075b88295b7855384549371835183726342638063706384538543b78260825342514275218421b790326087302130321075b8b098b2958295b985b0a453849764936492645493718351837083827374637263426380637063854390436082906253425142743260324031842132608730863021303210
private theorem box11302_15_gram24_checked : box11302_15_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box11302_15_gram24_run (by decide +kernel)

private def box11302_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram23_right.bind (run row11302Orientation.signs 7 0x8042843240323241423140313260))).map Grid.toRows)
private def box11302_15_gram25_run0 : Option (Grid 12) := box11302_15_gram25_run0Rows.map Grid.ofRows
private theorem box11302_15_gram25_run0_eq : (box11302_15_gram23_right.bind (run row11302Orientation.signs 7 0x8042843240323241423140313260)) = box11302_15_gram25_run0 := by decide +kernel

private theorem box11302_15_gram25_run : box11302_15_gram23_right.bind (run row11302Orientation.signs 7 0x8042843240323241423140313260) = box11302_15_gram25_run0 :=
  box11302_15_gram25_run0_eq

def box11302_15_gram25 : Tree 12 := .close 7 0x8042843240323241423140313260
private theorem box11302_15_gram25_checked : box11302_15_gram25.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram25_run (by decide +kernel)

def box11302_15_gram23 : Tree 12 := .split 154 0xa097829553848273726342638063706385436082534260328421217032608730321082955384718370838273726342638063706385436082534260328421217032608730863032108295538471837083827372634263806370638543608253428421217032608730321082955384718370838273726342638063706385436082534284212170873032108295538471837083827372634263806370638543608253428421217087303210829571837083827372634263806370638543608284212170873051203210509882957183708372638063706385436082906253428231842187302130321082958073426370638543608253428421213032108295854353428231842121303210829542638542823121303210829590439062213053989364326470836083876384634263816392433261 3 4 (40734229638507) box11302_15_gram24 box11302_15_gram25
private theorem box11302_15_gram23_checked : box11302_15_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11302_15_gram23_run box11302_15_gram23_left_eq box11302_15_gram23_right_eq box11302_15_gram24_checked box11302_15_gram25_checked

def box11302_15_gram19 : Tree 12 := .split 9 0x321075628540213093643264504284314031 3 6 (123585935014273) box11302_15_gram20 box11302_15_gram23
private theorem box11302_15_gram19_checked : box11302_15_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram19_run box11302_15_gram19_left_eq box11302_15_gram19_right_eq box11302_15_gram20_checked box11302_15_gram23_checked

private def box11302_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram18_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_15_gram26_run0 : Option (Grid 12) := box11302_15_gram26_run0Rows.map Grid.ofRows
private theorem box11302_15_gram26_run0_eq : (box11302_15_gram18_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_15_gram26_run0 := by decide +kernel

private theorem box11302_15_gram26_run : box11302_15_gram18_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_15_gram26_run0 :=
  box11302_15_gram26_run0_eq

def box11302_15_gram26 : Tree 12 := .close 3 0x432032644031
private theorem box11302_15_gram26_checked : box11302_15_gram26.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram26_run (by decide +kernel)

def box11302_15_gram18 : Tree 12 := .split 4 0xa073726370636031 3 4 (51592087323413) box11302_15_gram19 box11302_15_gram26
private theorem box11302_15_gram18_checked : box11302_15_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram18_run box11302_15_gram18_left_eq box11302_15_gram18_right_eq box11302_15_gram19_checked box11302_15_gram26_checked

private def box11302_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram17_right.bind (run row11302Orientation.signs 32 0x8452824184215421213032105186829586943264426365828542824184214321213051203210829563943264426365438542534292418241823143212130321032648463916381632163))).map Grid.toRows)
private def box11302_15_gram27_run0 : Option (Grid 12) := box11302_15_gram27_run0Rows.map Grid.ofRows
private theorem box11302_15_gram27_run0_eq : (box11302_15_gram17_right.bind (run row11302Orientation.signs 32 0x8452824184215421213032105186829586943264426365828542824184214321213051203210829563943264426365438542534292418241823143212130321032648463916381632163)) = box11302_15_gram27_run0 := by decide +kernel

private def box11302_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram27_run0.bind (run row11302Orientation.signs 5 0x84528241842154212130))).map Grid.toRows)
private def box11302_15_gram27_run32 : Option (Grid 12) := box11302_15_gram27_run32Rows.map Grid.ofRows
private theorem box11302_15_gram27_run32_eq : (box11302_15_gram27_run0.bind (run row11302Orientation.signs 5 0x84528241842154212130)) = box11302_15_gram27_run32 := by decide +kernel

private theorem box11302_15_gram27_run : box11302_15_gram17_right.bind (run row11302Orientation.signs 37 0x8452824184215421213032105186829586943264426365828542824184214321213051203210829563943264426365438542534292418241823143212130321032648463916381632163) = box11302_15_gram27_run32 :=
  run_from_eq row11302Orientation.signs 32 5 0x8452824184215421213032105186829586943264426365828542824184214321213051203210829563943264426365438542534292418241823143212130321032648463916381632163 box11302_15_gram27_run0_eq (box11302_15_gram27_run32_eq)

def box11302_15_gram27 : Tree 12 := .close 37 0x8452824184215421213032105186829586943264426365828542824184214321213051203210829563943264426365438542534292418241823143212130321032648463916381632163
private theorem box11302_15_gram27_checked : box11302_15_gram27.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram27_run (by decide +kernel)

def box11302_15_gram17 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (135330170433235) box11302_15_gram18 box11302_15_gram27
private theorem box11302_15_gram17_checked : box11302_15_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_15_gram17_run box11302_15_gram17_left_eq box11302_15_gram17_right_eq box11302_15_gram18_checked box11302_15_gram27_checked

private def box11302_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_15_gram16_right.bind (run row11302Orientation.signs 3 0x312032644362))).map Grid.toRows)
private def box11302_15_gram28_run0 : Option (Grid 12) := box11302_15_gram28_run0Rows.map Grid.ofRows
private theorem box11302_15_gram28_run0_eq : (box11302_15_gram16_right.bind (run row11302Orientation.signs 3 0x312032644362)) = box11302_15_gram28_run0 := by decide +kernel

private theorem box11302_15_gram28_run : box11302_15_gram16_right.bind (run row11302Orientation.signs 3 0x312032644362) = box11302_15_gram28_run0 :=
  box11302_15_gram28_run0_eq

def box11302_15_gram28 : Tree 12 := .close 3 0x312032644362
private theorem box11302_15_gram28_checked : box11302_15_gram28.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_15_gram28_run (by decide +kernel)

def box11302_15_gram16 : Tree 12 := .split 2 0x53626394 3 4 (73307802693224) box11302_15_gram17 box11302_15_gram28
private theorem box11302_15_gram16_checked : box11302_15_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_15_gram16_run box11302_15_gram16_left_eq box11302_15_gram16_right_eq box11302_15_gram17_checked box11302_15_gram28_checked

def box11302_15_gram0 : Tree 12 := .split 7 0x321084a985b49254654272612140 3 6 (111841699595311) box11302_15_gram1 box11302_15_gram16
private theorem box11302_15_gram0_checked : box11302_15_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_15_start = true :=
  Tree.checkToFrom_split_eq box11302_15_gram0_run box11302_15_gram0_left_eq box11302_15_gram0_right_eq box11302_15_gram1_checked box11302_15_gram16_checked

def box11302_15 : CoherenceTree 12 := .box box11302_15_gram0

theorem box11302_15_checked : box11302_15.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11302_15_gram0)
    box11302_15_start_eq box11302_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

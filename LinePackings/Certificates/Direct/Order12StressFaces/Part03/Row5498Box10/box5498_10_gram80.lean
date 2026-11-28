module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box10.Bounds

/-! # Gram checks for row 5498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram0_right.bind (run row5498Orientation.signs 8 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_10_gram80_run0 : Option (Grid 12) := box5498_10_gram80_run0Rows.map Grid.ofRows
private theorem box5498_10_gram80_run0_eq : (box5498_10_gram0_right.bind (run row5498Orientation.signs 8 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210)) = box5498_10_gram80_run0 := by decide +kernel

private def box5498_10_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram80_run0.bind (run row5498Orientation.signs 8 0x321072636032213032103261213032103261213032103261))).map Grid.toRows)
private def box5498_10_gram80_run8 : Option (Grid 12) := box5498_10_gram80_run8Rows.map Grid.ofRows
private theorem box5498_10_gram80_run8_eq : (box5498_10_gram80_run0.bind (run row5498Orientation.signs 8 0x321072636032213032103261213032103261213032103261)) = box5498_10_gram80_run8 := by decide +kernel

private def box5498_10_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram80_run8.bind (run row5498Orientation.signs 4 0x3210726360322130))).map Grid.toRows)
private def box5498_10_gram80_run16 : Option (Grid 12) := box5498_10_gram80_run16Rows.map Grid.ofRows
private theorem box5498_10_gram80_run16_eq : (box5498_10_gram80_run8.bind (run row5498Orientation.signs 4 0x3210726360322130)) = box5498_10_gram80_run16 := by decide +kernel

private theorem box5498_10_gram80_run : box5498_10_gram0_right.bind (run row5498Orientation.signs 20 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210) = box5498_10_gram80_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210 box5498_10_gram80_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x321072636032213032103261213032103261213032103261 box5498_10_gram80_run8_eq (box5498_10_gram80_run16_eq))

private def box5498_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram80_run16 0 0 3 8 (114965182942012) false).map Grid.toRows)
private def box5498_10_gram80_left : Option (Grid 12) := box5498_10_gram80_leftRows.map Grid.ofRows
private theorem box5498_10_gram80_left_eq : splitChild? row5498Orientation.signs box5498_10_gram80_run16 0 0 3 8 (114965182942012) false = box5498_10_gram80_left := by decide +kernel

private def box5498_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram80_run16 0 0 3 8 (114965182942012) true).map Grid.toRows)
private def box5498_10_gram80_right : Option (Grid 12) := box5498_10_gram80_rightRows.map Grid.ofRows
private theorem box5498_10_gram80_right_eq : splitChild? row5498Orientation.signs box5498_10_gram80_run16 0 0 3 8 (114965182942012) true = box5498_10_gram80_right := by decide +kernel

private def box5498_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram80_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_10_gram81_run0 : Option (Grid 12) := box5498_10_gram81_run0Rows.map Grid.ofRows
private theorem box5498_10_gram81_run0_eq : (box5498_10_gram80_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_10_gram81_run0 := by decide +kernel

private theorem box5498_10_gram81_run : box5498_10_gram80_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_10_gram81_run0 :=
  box5498_10_gram81_run0_eq

private def box5498_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram81_run0 0 0 2 8 (-70267208676881) false).map Grid.toRows)
private def box5498_10_gram81_left : Option (Grid 12) := box5498_10_gram81_leftRows.map Grid.ofRows
private theorem box5498_10_gram81_left_eq : splitChild? row5498Orientation.signs box5498_10_gram81_run0 0 0 2 8 (-70267208676881) false = box5498_10_gram81_left := by decide +kernel

private def box5498_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram81_run0 0 0 2 8 (-70267208676881) true).map Grid.toRows)
private def box5498_10_gram81_right : Option (Grid 12) := box5498_10_gram81_rightRows.map Grid.ofRows
private theorem box5498_10_gram81_right_eq : splitChild? row5498Orientation.signs box5498_10_gram81_run0 0 0 2 8 (-70267208676881) true = box5498_10_gram81_right := by decide +kernel

private def box5498_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram81_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_10_gram82_run0 : Option (Grid 12) := box5498_10_gram82_run0Rows.map Grid.ofRows
private theorem box5498_10_gram82_run0_eq : (box5498_10_gram81_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_10_gram82_run0 := by decide +kernel

private theorem box5498_10_gram82_run : box5498_10_gram81_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_10_gram82_run0 :=
  box5498_10_gram82_run0_eq

private def box5498_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram82_run0 0 0 3 8 (69685450903131) false).map Grid.toRows)
private def box5498_10_gram82_left : Option (Grid 12) := box5498_10_gram82_leftRows.map Grid.ofRows
private theorem box5498_10_gram82_left_eq : splitChild? row5498Orientation.signs box5498_10_gram82_run0 0 0 3 8 (69685450903131) false = box5498_10_gram82_left := by decide +kernel

private def box5498_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram82_run0 0 0 3 8 (69685450903131) true).map Grid.toRows)
private def box5498_10_gram82_right : Option (Grid 12) := box5498_10_gram82_rightRows.map Grid.ofRows
private theorem box5498_10_gram82_right_eq : splitChild? row5498Orientation.signs box5498_10_gram82_run0 0 0 3 8 (69685450903131) true = box5498_10_gram82_right := by decide +kernel

private def box5498_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram82_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a4748371838062813286724381723132807285718380738132))).map Grid.toRows)
private def box5498_10_gram83_run0 : Option (Grid 12) := box5498_10_gram83_run0Rows.map Grid.ofRows
private theorem box5498_10_gram83_run0_eq : (box5498_10_gram82_left.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a4748371838062813286724381723132807285718380738132)) = box5498_10_gram83_run0 := by decide +kernel

private def box5498_10_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram83_run0.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483718380628132))).map Grid.toRows)
private def box5498_10_gram83_run8 : Option (Grid 12) := box5498_10_gram83_run8Rows.map Grid.ofRows
private theorem box5498_10_gram83_run8_eq : (box5498_10_gram83_run0.bind (run row5498Orientation.signs 8 0x32102173326132802130728575a47483718380628132)) = box5498_10_gram83_run8 := by decide +kernel

private def box5498_10_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram83_run8.bind (run row5498Orientation.signs 3 0x321021733261))).map Grid.toRows)
private def box5498_10_gram83_run16 : Option (Grid 12) := box5498_10_gram83_run16Rows.map Grid.ofRows
private theorem box5498_10_gram83_run16_eq : (box5498_10_gram83_run8.bind (run row5498Orientation.signs 3 0x321021733261)) = box5498_10_gram83_run16 := by decide +kernel

private theorem box5498_10_gram83_run : box5498_10_gram82_left.bind (run row5498Orientation.signs 19 0x32102173326132802130728575a4748371838062813286724381723132807285718380738132) = box5498_10_gram83_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x32102173326132802130728575a4748371838062813286724381723132807285718380738132 box5498_10_gram83_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x32102173326132802130728575a47483718380628132 box5498_10_gram83_run8_eq (box5498_10_gram83_run16_eq))

def box5498_10_gram83 : Tree 12 := .close 19 0x32102173326132802130728575a4748371838062813286724381723132807285718380738132
private theorem box5498_10_gram83_checked : box5498_10_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram83_run (by decide +kernel)

private theorem box5498_10_gram84_run : box5498_10_gram82_right.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram82_right :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram82_right

private def box5498_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram82_right 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram84_left : Option (Grid 12) := box5498_10_gram84_leftRows.map Grid.ofRows
private theorem box5498_10_gram84_left_eq : splitChild? row5498Orientation.signs box5498_10_gram82_right 0 0 2 3 (84284520455914) false = box5498_10_gram84_left := by decide +kernel

private def box5498_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram82_right 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram84_right : Option (Grid 12) := box5498_10_gram84_rightRows.map Grid.ofRows
private theorem box5498_10_gram84_right_eq : splitChild? row5498Orientation.signs box5498_10_gram82_right 0 0 2 3 (84284520455914) true = box5498_10_gram84_right := by decide +kernel

private def box5498_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram84_left.bind (run row5498Orientation.signs 8 0x60323281823183212163813232612130))).map Grid.toRows)
private def box5498_10_gram85_run0 : Option (Grid 12) := box5498_10_gram85_run0Rows.map Grid.ofRows
private theorem box5498_10_gram85_run0_eq : (box5498_10_gram84_left.bind (run row5498Orientation.signs 8 0x60323281823183212163813232612130)) = box5498_10_gram85_run0 := by decide +kernel

private theorem box5498_10_gram85_run : box5498_10_gram84_left.bind (run row5498Orientation.signs 8 0x60323281823183212163813232612130) = box5498_10_gram85_run0 :=
  box5498_10_gram85_run0_eq

def box5498_10_gram85 : Tree 12 := .close 8 0x60323281823183212163813232612130
private theorem box5498_10_gram85_checked : box5498_10_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram84_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram85_run (by decide +kernel)

private def box5498_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130))).map Grid.toRows)
private def box5498_10_gram86_run0 : Option (Grid 12) := box5498_10_gram86_run0Rows.map Grid.ofRows
private theorem box5498_10_gram86_run0_eq : (box5498_10_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130)) = box5498_10_gram86_run0 := by decide +kernel

private theorem box5498_10_gram86_run : box5498_10_gram84_right.bind (run row5498Orientation.signs 8 0x32102183832121303210816286322130) = box5498_10_gram86_run0 :=
  box5498_10_gram86_run0_eq

def box5498_10_gram86 : Tree 12 := .close 8 0x32102183832121303210816286322130
private theorem box5498_10_gram86_checked : box5498_10_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram84_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram86_run (by decide +kernel)

def box5498_10_gram84 : Tree 12 := .split 0 0x0 2 3 (84284520455914) box5498_10_gram85 box5498_10_gram86
private theorem box5498_10_gram84_checked : box5498_10_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram82_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram84_run box5498_10_gram84_left_eq box5498_10_gram84_right_eq box5498_10_gram85_checked box5498_10_gram86_checked

def box5498_10_gram82 : Tree 12 := .split 1 0x8062 3 8 (69685450903131) box5498_10_gram83 box5498_10_gram84
private theorem box5498_10_gram82_checked : box5498_10_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram82_run box5498_10_gram82_left_eq box5498_10_gram82_right_eq box5498_10_gram83_checked box5498_10_gram84_checked

private def box5498_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram81_right.bind (run row5498Orientation.signs 8 0x8320807383213280837081308052506265828621))).map Grid.toRows)
private def box5498_10_gram87_run0 : Option (Grid 12) := box5498_10_gram87_run0Rows.map Grid.ofRows
private theorem box5498_10_gram87_run0_eq : (box5498_10_gram81_right.bind (run row5498Orientation.signs 8 0x8320807383213280837081308052506265828621)) = box5498_10_gram87_run0 := by decide +kernel

private def box5498_10_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram87_run0.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_10_gram87_run8 : Option (Grid 12) := box5498_10_gram87_run8Rows.map Grid.ofRows
private theorem box5498_10_gram87_run8_eq : (box5498_10_gram87_run0.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_10_gram87_run8 := by decide +kernel

private theorem box5498_10_gram87_run : box5498_10_gram81_right.bind (run row5498Orientation.signs 10 0x8320807383213280837081308052506265828621) = box5498_10_gram87_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8320807383213280837081308052506265828621 box5498_10_gram87_run0_eq (box5498_10_gram87_run8_eq)

def box5498_10_gram87 : Tree 12 := .close 10 0x8320807383213280837081308052506265828621
private theorem box5498_10_gram87_checked : box5498_10_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram81_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram87_run (by decide +kernel)

def box5498_10_gram81 : Tree 12 := .split 1 0x8073 2 8 (-70267208676881) box5498_10_gram82 box5498_10_gram87
private theorem box5498_10_gram81_checked : box5498_10_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram81_run box5498_10_gram81_left_eq box5498_10_gram81_right_eq box5498_10_gram82_checked box5498_10_gram87_checked

private def box5498_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram80_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_10_gram88_run0 : Option (Grid 12) := box5498_10_gram88_run0Rows.map Grid.ofRows
private theorem box5498_10_gram88_run0_eq : (box5498_10_gram80_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_10_gram88_run0 := by decide +kernel

private theorem box5498_10_gram88_run : box5498_10_gram80_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_10_gram88_run0 :=
  box5498_10_gram88_run0_eq

private def box5498_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram88_run0 0 0 2 8 (-70267208676881) false).map Grid.toRows)
private def box5498_10_gram88_left : Option (Grid 12) := box5498_10_gram88_leftRows.map Grid.ofRows
private theorem box5498_10_gram88_left_eq : splitChild? row5498Orientation.signs box5498_10_gram88_run0 0 0 2 8 (-70267208676881) false = box5498_10_gram88_left := by decide +kernel

private def box5498_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram88_run0 0 0 2 8 (-70267208676881) true).map Grid.toRows)
private def box5498_10_gram88_right : Option (Grid 12) := box5498_10_gram88_rightRows.map Grid.ofRows
private theorem box5498_10_gram88_right_eq : splitChild? row5498Orientation.signs box5498_10_gram88_run0 0 0 2 8 (-70267208676881) true = box5498_10_gram88_right := by decide +kernel

private def box5498_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram88_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_10_gram89_run0 : Option (Grid 12) := box5498_10_gram89_run0Rows.map Grid.ofRows
private theorem box5498_10_gram89_run0_eq : (box5498_10_gram88_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_10_gram89_run0 := by decide +kernel

private theorem box5498_10_gram89_run : box5498_10_gram88_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_10_gram89_run0 :=
  box5498_10_gram89_run0_eq

private def box5498_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram89_run0 0 0 3 8 (160244914980893) false).map Grid.toRows)
private def box5498_10_gram89_left : Option (Grid 12) := box5498_10_gram89_leftRows.map Grid.ofRows
private theorem box5498_10_gram89_left_eq : splitChild? row5498Orientation.signs box5498_10_gram89_run0 0 0 3 8 (160244914980893) false = box5498_10_gram89_left := by decide +kernel

private def box5498_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram89_run0 0 0 3 8 (160244914980893) true).map Grid.toRows)
private def box5498_10_gram89_right : Option (Grid 12) := box5498_10_gram89_rightRows.map Grid.ofRows
private theorem box5498_10_gram89_right_eq : splitChild? row5498Orientation.signs box5498_10_gram89_run0 0 0 3 8 (160244914980893) true = box5498_10_gram89_right := by decide +kernel

private theorem box5498_10_gram90_run : box5498_10_gram89_left.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram89_left :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram89_left

private def box5498_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram89_left 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram90_left : Option (Grid 12) := box5498_10_gram90_leftRows.map Grid.ofRows
private theorem box5498_10_gram90_left_eq : splitChild? row5498Orientation.signs box5498_10_gram89_left 0 0 2 3 (84284520455914) false = box5498_10_gram90_left := by decide +kernel

private def box5498_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram89_left 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram90_right : Option (Grid 12) := box5498_10_gram90_rightRows.map Grid.ofRows
private theorem box5498_10_gram90_right_eq : splitChild? row5498Orientation.signs box5498_10_gram89_left 0 0 2 3 (84284520455914) true = box5498_10_gram90_right := by decide +kernel

private def box5498_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130))).map Grid.toRows)
private def box5498_10_gram91_run0 : Option (Grid 12) := box5498_10_gram91_run0Rows.map Grid.ofRows
private theorem box5498_10_gram91_run0_eq : (box5498_10_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130)) = box5498_10_gram91_run0 := by decide +kernel

private theorem box5498_10_gram91_run : box5498_10_gram90_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130) = box5498_10_gram91_run0 :=
  box5498_10_gram91_run0_eq

def box5498_10_gram91 : Tree 12 := .close 8 0x83212130328772838162863272312130
private theorem box5498_10_gram91_checked : box5498_10_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram91_run (by decide +kernel)

private def box5498_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram90_right.bind (run row5498Orientation.signs 7 0x8063862183213210816286322130))).map Grid.toRows)
private def box5498_10_gram92_run0 : Option (Grid 12) := box5498_10_gram92_run0Rows.map Grid.ofRows
private theorem box5498_10_gram92_run0_eq : (box5498_10_gram90_right.bind (run row5498Orientation.signs 7 0x8063862183213210816286322130)) = box5498_10_gram92_run0 := by decide +kernel

private theorem box5498_10_gram92_run : box5498_10_gram90_right.bind (run row5498Orientation.signs 7 0x8063862183213210816286322130) = box5498_10_gram92_run0 :=
  box5498_10_gram92_run0_eq

def box5498_10_gram92 : Tree 12 := .close 7 0x8063862183213210816286322130
private theorem box5498_10_gram92_checked : box5498_10_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram92_run (by decide +kernel)

def box5498_10_gram90 : Tree 12 := .split 0 0x0 2 3 (84284520455914) box5498_10_gram91 box5498_10_gram92
private theorem box5498_10_gram90_checked : box5498_10_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram90_run box5498_10_gram90_left_eq box5498_10_gram90_right_eq box5498_10_gram91_checked box5498_10_gram92_checked

private def box5498_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram89_right.bind (run row5498Orientation.signs 8 0x7420421042b8b28672857584726140317480b47074814381803140314387b0877183b0838162806286318031))).map Grid.toRows)
private def box5498_10_gram93_run0 : Option (Grid 12) := box5498_10_gram93_run0Rows.map Grid.ofRows
private theorem box5498_10_gram93_run0_eq : (box5498_10_gram89_right.bind (run row5498Orientation.signs 8 0x7420421042b8b28672857584726140317480b47074814381803140314387b0877183b0838162806286318031)) = box5498_10_gram93_run0 := by decide +kernel

private def box5498_10_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram93_run0.bind (run row5498Orientation.signs 8 0x7420421042b8b28672857584726140317480b4707481438180314031))).map Grid.toRows)
private def box5498_10_gram93_run8 : Option (Grid 12) := box5498_10_gram93_run8Rows.map Grid.ofRows
private theorem box5498_10_gram93_run8_eq : (box5498_10_gram93_run0.bind (run row5498Orientation.signs 8 0x7420421042b8b28672857584726140317480b4707481438180314031)) = box5498_10_gram93_run8 := by decide +kernel

private def box5498_10_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram93_run8.bind (run row5498Orientation.signs 6 0x7420421042b8b28672857584))).map Grid.toRows)
private def box5498_10_gram93_run16 : Option (Grid 12) := box5498_10_gram93_run16Rows.map Grid.ofRows
private theorem box5498_10_gram93_run16_eq : (box5498_10_gram93_run8.bind (run row5498Orientation.signs 6 0x7420421042b8b28672857584)) = box5498_10_gram93_run16 := by decide +kernel

private theorem box5498_10_gram93_run : box5498_10_gram89_right.bind (run row5498Orientation.signs 22 0x7420421042b8b28672857584726140317480b47074814381803140314387b0877183b0838162806286318031) = box5498_10_gram93_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x7420421042b8b28672857584726140317480b47074814381803140314387b0877183b0838162806286318031 box5498_10_gram93_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x7420421042b8b28672857584726140317480b4707481438180314031 box5498_10_gram93_run8_eq (box5498_10_gram93_run16_eq))

def box5498_10_gram93 : Tree 12 := .close 22 0x7420421042b8b28672857584726140317480b47074814381803140314387b0877183b0838162806286318031
private theorem box5498_10_gram93_checked : box5498_10_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram93_run (by decide +kernel)

def box5498_10_gram89 : Tree 12 := .split 1 0x7285 3 8 (160244914980893) box5498_10_gram90 box5498_10_gram93
private theorem box5498_10_gram89_checked : box5498_10_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram88_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram89_run box5498_10_gram89_left_eq box5498_10_gram89_right_eq box5498_10_gram90_checked box5498_10_gram93_checked

private def box5498_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram88_right.bind (run row5498Orientation.signs 8 0x82318321328081302130328683628062803186218321863081306082836280528632803186218321836250628132862165828362816286328621))).map Grid.toRows)
private def box5498_10_gram94_run0 : Option (Grid 12) := box5498_10_gram94_run0Rows.map Grid.ofRows
private theorem box5498_10_gram94_run0_eq : (box5498_10_gram88_right.bind (run row5498Orientation.signs 8 0x82318321328081302130328683628062803186218321863081306082836280528632803186218321836250628132862165828362816286328621)) = box5498_10_gram94_run0 := by decide +kernel

private def box5498_10_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram94_run0.bind (run row5498Orientation.signs 8 0x823183213280813021303286836280628031862183218630813060828362805286328031862183218362))).map Grid.toRows)
private def box5498_10_gram94_run8 : Option (Grid 12) := box5498_10_gram94_run8Rows.map Grid.ofRows
private theorem box5498_10_gram94_run8_eq : (box5498_10_gram94_run0.bind (run row5498Orientation.signs 8 0x823183213280813021303286836280628031862183218630813060828362805286328031862183218362)) = box5498_10_gram94_run8 := by decide +kernel

private def box5498_10_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram94_run8.bind (run row5498Orientation.signs 8 0x8231832132808130213032868362806280318621832186308130))).map Grid.toRows)
private def box5498_10_gram94_run16 : Option (Grid 12) := box5498_10_gram94_run16Rows.map Grid.ofRows
private theorem box5498_10_gram94_run16_eq : (box5498_10_gram94_run8.bind (run row5498Orientation.signs 8 0x8231832132808130213032868362806280318621832186308130)) = box5498_10_gram94_run16 := by decide +kernel

private def box5498_10_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram94_run16.bind (run row5498Orientation.signs 5 0x82318321328081302130))).map Grid.toRows)
private def box5498_10_gram94_run24 : Option (Grid 12) := box5498_10_gram94_run24Rows.map Grid.ofRows
private theorem box5498_10_gram94_run24_eq : (box5498_10_gram94_run16.bind (run row5498Orientation.signs 5 0x82318321328081302130)) = box5498_10_gram94_run24 := by decide +kernel

private theorem box5498_10_gram94_run : box5498_10_gram88_right.bind (run row5498Orientation.signs 29 0x82318321328081302130328683628062803186218321863081306082836280528632803186218321836250628132862165828362816286328621) = box5498_10_gram94_run24 :=
  run_from_eq row5498Orientation.signs 8 21 0x82318321328081302130328683628062803186218321863081306082836280528632803186218321836250628132862165828362816286328621 box5498_10_gram94_run0_eq (run_from_eq row5498Orientation.signs 8 13 0x823183213280813021303286836280628031862183218630813060828362805286328031862183218362 box5498_10_gram94_run8_eq (run_from_eq row5498Orientation.signs 8 5 0x8231832132808130213032868362806280318621832186308130 box5498_10_gram94_run16_eq (box5498_10_gram94_run24_eq)))

def box5498_10_gram94 : Tree 12 := .close 29 0x82318321328081302130328683628062803186218321863081306082836280528632803186218321836250628132862165828362816286328621
private theorem box5498_10_gram94_checked : box5498_10_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram88_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram94_run (by decide +kernel)

def box5498_10_gram88 : Tree 12 := .split 1 0x8173 2 8 (-70267208676881) box5498_10_gram89 box5498_10_gram94
private theorem box5498_10_gram88_checked : box5498_10_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram88_run box5498_10_gram88_left_eq box5498_10_gram88_right_eq box5498_10_gram89_checked box5498_10_gram94_checked

def box5498_10_gram80 : Tree 12 := .split 20 0x32107263603221303210326121303210326121303210326121303210326121303210326121303210 3 8 (114965182942012) box5498_10_gram81 box5498_10_gram88
theorem box5498_10_gram80_checked : box5498_10_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram80_run box5498_10_gram80_left_eq box5498_10_gram80_right_eq box5498_10_gram81_checked box5498_10_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

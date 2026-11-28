module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26397 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26397_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26397Pattern row26397Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box26397_1_start : Option (Grid 12) := box26397_1_startRows.map Grid.ofRows
private theorem box26397_1_start_eq : (some (angleStart row26397Pattern row26397Cuts (204157319045446, 204526754952379))) = box26397_1_start := by decide +kernel

private def box26397_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_start.bind (run row26397Orientation.signs 6 0x3210216095a3904352616031))).map Grid.toRows)
private def box26397_1_gram0_run0 : Option (Grid 12) := box26397_1_gram0_run0Rows.map Grid.ofRows
private theorem box26397_1_gram0_run0_eq : (box26397_1_start.bind (run row26397Orientation.signs 6 0x3210216095a3904352616031)) = box26397_1_gram0_run0 := by decide +kernel

private theorem box26397_1_gram0_run : box26397_1_start.bind (run row26397Orientation.signs 6 0x3210216095a3904352616031) = box26397_1_gram0_run0 :=
  box26397_1_gram0_run0_eq

private def box26397_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box26397_1_gram0_left : Option (Grid 12) := box26397_1_gram0_leftRows.map Grid.ofRows
private theorem box26397_1_gram0_left_eq : splitChild? row26397Orientation.signs box26397_1_gram0_run0 0 0 4 7 (-109603744591010) false = box26397_1_gram0_left := by decide +kernel

private def box26397_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box26397_1_gram0_right : Option (Grid 12) := box26397_1_gram0_rightRows.map Grid.ofRows
private theorem box26397_1_gram0_right_eq : splitChild? row26397Orientation.signs box26397_1_gram0_run0 0 0 4 7 (-109603744591010) true = box26397_1_gram0_right := by decide +kernel

private theorem box26397_1_gram1_run : box26397_1_gram0_left.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram0_left :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram0_left

private def box26397_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_left 0 0 2 4 (-109108808096549) false).map Grid.toRows)
private def box26397_1_gram1_left : Option (Grid 12) := box26397_1_gram1_leftRows.map Grid.ofRows
private theorem box26397_1_gram1_left_eq : splitChild? row26397Orientation.signs box26397_1_gram0_left 0 0 2 4 (-109108808096549) false = box26397_1_gram1_left := by decide +kernel

private def box26397_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_left 0 0 2 4 (-109108808096549) true).map Grid.toRows)
private def box26397_1_gram1_right : Option (Grid 12) := box26397_1_gram1_rightRows.map Grid.ofRows
private theorem box26397_1_gram1_right_eq : splitChild? row26397Orientation.signs box26397_1_gram0_left 0 0 2 4 (-109108808096549) true = box26397_1_gram1_right := by decide +kernel

private def box26397_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_1_gram2_run0 : Option (Grid 12) := box26397_1_gram2_run0Rows.map Grid.ofRows
private theorem box26397_1_gram2_run0_eq : (box26397_1_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_1_gram2_run0 := by decide +kernel

private theorem box26397_1_gram2_run : box26397_1_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_1_gram2_run0 :=
  box26397_1_gram2_run0_eq

private def box26397_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram2_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box26397_1_gram2_left : Option (Grid 12) := box26397_1_gram2_leftRows.map Grid.ofRows
private theorem box26397_1_gram2_left_eq : splitChild? row26397Orientation.signs box26397_1_gram2_run0 0 0 4 7 (-157065249771695) false = box26397_1_gram2_left := by decide +kernel

private def box26397_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram2_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box26397_1_gram2_right : Option (Grid 12) := box26397_1_gram2_rightRows.map Grid.ofRows
private theorem box26397_1_gram2_right_eq : splitChild? row26397Orientation.signs box26397_1_gram2_run0 0 0 4 7 (-157065249771695) true = box26397_1_gram2_right := by decide +kernel

private def box26397_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_1_gram3_run0 : Option (Grid 12) := box26397_1_gram3_run0Rows.map Grid.ofRows
private theorem box26397_1_gram3_run0_eq : (box26397_1_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_1_gram3_run0 := by decide +kernel

private theorem box26397_1_gram3_run : box26397_1_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_1_gram3_run0 :=
  box26397_1_gram3_run0_eq

def box26397_1_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_1_gram3_checked : box26397_1_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram3_run (by decide +kernel)

private theorem box26397_1_gram4_run : box26397_1_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram2_right

private def box26397_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram2_right 0 0 2 4 (-149824200708787) false).map Grid.toRows)
private def box26397_1_gram4_left : Option (Grid 12) := box26397_1_gram4_leftRows.map Grid.ofRows
private theorem box26397_1_gram4_left_eq : splitChild? row26397Orientation.signs box26397_1_gram2_right 0 0 2 4 (-149824200708787) false = box26397_1_gram4_left := by decide +kernel

private def box26397_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram2_right 0 0 2 4 (-149824200708787) true).map Grid.toRows)
private def box26397_1_gram4_right : Option (Grid 12) := box26397_1_gram4_rightRows.map Grid.ofRows
private theorem box26397_1_gram4_right_eq : splitChild? row26397Orientation.signs box26397_1_gram2_right 0 0 2 4 (-149824200708787) true = box26397_1_gram4_right := by decide +kernel

private def box26397_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_1_gram5_run0 : Option (Grid 12) := box26397_1_gram5_run0Rows.map Grid.ofRows
private theorem box26397_1_gram5_run0_eq : (box26397_1_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_1_gram5_run0 := by decide +kernel

private theorem box26397_1_gram5_run : box26397_1_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_1_gram5_run0 :=
  box26397_1_gram5_run0_eq

def box26397_1_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_1_gram5_checked : box26397_1_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram5_run (by decide +kernel)

private def box26397_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram4_right.bind (run row26397Orientation.signs 9 0x92535432b251b16571945293904291329274))).map Grid.toRows)
private def box26397_1_gram6_run0 : Option (Grid 12) := box26397_1_gram6_run0Rows.map Grid.ofRows
private theorem box26397_1_gram6_run0_eq : (box26397_1_gram4_right.bind (run row26397Orientation.signs 9 0x92535432b251b16571945293904291329274)) = box26397_1_gram6_run0 := by decide +kernel

private theorem box26397_1_gram6_run : box26397_1_gram4_right.bind (run row26397Orientation.signs 9 0x92535432b251b16571945293904291329274) = box26397_1_gram6_run0 :=
  box26397_1_gram6_run0_eq

private def box26397_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram6_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box26397_1_gram6_left : Option (Grid 12) := box26397_1_gram6_leftRows.map Grid.ofRows
private theorem box26397_1_gram6_left_eq : splitChild? row26397Orientation.signs box26397_1_gram6_run0 0 0 4 7 (-133334497181353) false = box26397_1_gram6_left := by decide +kernel

private def box26397_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram6_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box26397_1_gram6_right : Option (Grid 12) := box26397_1_gram6_rightRows.map Grid.ofRows
private theorem box26397_1_gram6_right_eq : splitChild? row26397Orientation.signs box26397_1_gram6_run0 0 0 4 7 (-133334497181353) true = box26397_1_gram6_right := by decide +kernel

private def box26397_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram6_left.bind (run row26397Orientation.signs 20 0x54b7b4975497b9a5ba8585747593b9629532753273a975943294a784758496749274736476428471))).map Grid.toRows)
private def box26397_1_gram7_run0 : Option (Grid 12) := box26397_1_gram7_run0Rows.map Grid.ofRows
private theorem box26397_1_gram7_run0_eq : (box26397_1_gram6_left.bind (run row26397Orientation.signs 20 0x54b7b4975497b9a5ba8585747593b9629532753273a975943294a784758496749274736476428471)) = box26397_1_gram7_run0 := by decide +kernel

private theorem box26397_1_gram7_run : box26397_1_gram6_left.bind (run row26397Orientation.signs 20 0x54b7b4975497b9a5ba8585747593b9629532753273a975943294a784758496749274736476428471) = box26397_1_gram7_run0 :=
  box26397_1_gram7_run0_eq

def box26397_1_gram7 : Tree 12 := .close 20 0x54b7b4975497b9a5ba8585747593b9629532753273a975943294a784758496749274736476428471
private theorem box26397_1_gram7_checked : box26397_1_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram7_run (by decide +kernel)

private def box26397_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram6_right.bind (run row26397Orientation.signs 32 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a29352935093925390729532753291329041329063407194736492536092907295329132904132909640634054107584916452935093925360929072847163943294719470949674927471647642))).map Grid.toRows)
private def box26397_1_gram8_run0 : Option (Grid 12) := box26397_1_gram8_run0Rows.map Grid.ofRows
private theorem box26397_1_gram8_run0_eq : (box26397_1_gram6_right.bind (run row26397Orientation.signs 32 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a29352935093925390729532753291329041329063407194736492536092907295329132904132909640634054107584916452935093925360929072847163943294719470949674927471647642)) = box26397_1_gram8_run0 := by decide +kernel

private def box26397_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram8_run0.bind (run row26397Orientation.signs 32 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a293529350939253907295327532))).map Grid.toRows)
private def box26397_1_gram8_run32 : Option (Grid 12) := box26397_1_gram8_run32Rows.map Grid.ofRows
private theorem box26397_1_gram8_run32_eq : (box26397_1_gram8_run0.bind (run row26397Orientation.signs 32 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a293529350939253907295327532)) = box26397_1_gram8_run32 := by decide +kernel

private def box26397_1_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram8_run32.bind (run row26397Orientation.signs 30 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b25132909640))).map Grid.toRows)
private def box26397_1_gram8_run64 : Option (Grid 12) := box26397_1_gram8_run64Rows.map Grid.ofRows
private theorem box26397_1_gram8_run64_eq : (box26397_1_gram8_run32.bind (run row26397Orientation.signs 30 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b25132909640)) = box26397_1_gram8_run64 := by decide +kernel

private theorem box26397_1_gram8_run : box26397_1_gram6_right.bind (run row26397Orientation.signs 94 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a29352935093925390729532753291329041329063407194736492536092907295329132904132909640634054107584916452935093925360929072847163943294719470949674927471647642) = box26397_1_gram8_run64 :=
  run_from_eq row26397Orientation.signs 32 62 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a29352935093925390729532753291329041329063407194736492536092907295329132904132909640634054107584916452935093925360929072847163943294719470949674927471647642 box26397_1_gram8_run0_eq (run_from_eq row26397Orientation.signs 32 30 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a293529350939253907295327532 box26397_1_gram8_run32_eq (box26397_1_gram8_run64_eq))

def box26397_1_gram8 : Tree 12 := .close 94 0x92b6b29696b5b9a5b2646593b962b4629532b25163403210ba97b49721b5b175b264529392536092b962b462a73295327532b261b951b251329096409140b49721b57395b1759054a29352935093a25392539072b96295327532b261b951b2513290964091405410b17575947364a29352935093925390729532753291329041329063407194736492536092907295329132904132909640634054107584916452935093925360929072847163943294719470949674927471647642
private theorem box26397_1_gram8_checked : box26397_1_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram8_run (by decide +kernel)

def box26397_1_gram6 : Tree 12 := .split 9 0x92535432b251b16571945293904291329274 4 7 (-133334497181353) box26397_1_gram7 box26397_1_gram8
private theorem box26397_1_gram6_checked : box26397_1_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram6_run box26397_1_gram6_left_eq box26397_1_gram6_right_eq box26397_1_gram7_checked box26397_1_gram8_checked

def box26397_1_gram4 : Tree 12 := .split 0 0x0 2 4 (-149824200708787) box26397_1_gram5 box26397_1_gram6
private theorem box26397_1_gram4_checked : box26397_1_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram4_run box26397_1_gram4_left_eq box26397_1_gram4_right_eq box26397_1_gram5_checked box26397_1_gram6_checked

def box26397_1_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-157065249771695) box26397_1_gram3 box26397_1_gram4
private theorem box26397_1_gram2_checked : box26397_1_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram2_run box26397_1_gram2_left_eq box26397_1_gram2_right_eq box26397_1_gram3_checked box26397_1_gram4_checked

private theorem box26397_1_gram9_run : box26397_1_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram1_right

private def box26397_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram1_right 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box26397_1_gram9_left : Option (Grid 12) := box26397_1_gram9_leftRows.map Grid.ofRows
private theorem box26397_1_gram9_left_eq : splitChild? row26397Orientation.signs box26397_1_gram1_right 0 0 4 7 (-157065249771695) false = box26397_1_gram9_left := by decide +kernel

private def box26397_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram1_right 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box26397_1_gram9_right : Option (Grid 12) := box26397_1_gram9_rightRows.map Grid.ofRows
private theorem box26397_1_gram9_right_eq : splitChild? row26397Orientation.signs box26397_1_gram1_right 0 0 4 7 (-157065249771695) true = box26397_1_gram9_right := by decide +kernel

private def box26397_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram9_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_1_gram10_run0 : Option (Grid 12) := box26397_1_gram10_run0Rows.map Grid.ofRows
private theorem box26397_1_gram10_run0_eq : (box26397_1_gram9_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_1_gram10_run0 := by decide +kernel

private theorem box26397_1_gram10_run : box26397_1_gram9_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_1_gram10_run0 :=
  box26397_1_gram10_run0_eq

def box26397_1_gram10 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_1_gram10_checked : box26397_1_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram10_run (by decide +kernel)

private def box26397_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram9_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_1_gram11_run0 : Option (Grid 12) := box26397_1_gram11_run0Rows.map Grid.ofRows
private theorem box26397_1_gram11_run0_eq : (box26397_1_gram9_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_1_gram11_run0 := by decide +kernel

private theorem box26397_1_gram11_run : box26397_1_gram9_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_1_gram11_run0 :=
  box26397_1_gram11_run0_eq

private def box26397_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram11_run0 0 0 2 4 (-61894771163095) false).map Grid.toRows)
private def box26397_1_gram11_left : Option (Grid 12) := box26397_1_gram11_leftRows.map Grid.ofRows
private theorem box26397_1_gram11_left_eq : splitChild? row26397Orientation.signs box26397_1_gram11_run0 0 0 2 4 (-61894771163095) false = box26397_1_gram11_left := by decide +kernel

private def box26397_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram11_run0 0 0 2 4 (-61894771163095) true).map Grid.toRows)
private def box26397_1_gram11_right : Option (Grid 12) := box26397_1_gram11_rightRows.map Grid.ofRows
private theorem box26397_1_gram11_right_eq : splitChild? row26397Orientation.signs box26397_1_gram11_run0 0 0 2 4 (-61894771163095) true = box26397_1_gram11_right := by decide +kernel

private def box26397_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram11_left.bind (run row26397Orientation.signs 2 0x52939274))).map Grid.toRows)
private def box26397_1_gram12_run0 : Option (Grid 12) := box26397_1_gram12_run0Rows.map Grid.ofRows
private theorem box26397_1_gram12_run0_eq : (box26397_1_gram11_left.bind (run row26397Orientation.signs 2 0x52939274)) = box26397_1_gram12_run0 := by decide +kernel

private theorem box26397_1_gram12_run : box26397_1_gram11_left.bind (run row26397Orientation.signs 2 0x52939274) = box26397_1_gram12_run0 :=
  box26397_1_gram12_run0_eq

private def box26397_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram12_run0 0 0 4 7 (-133334497181353) false).map Grid.toRows)
private def box26397_1_gram12_left : Option (Grid 12) := box26397_1_gram12_leftRows.map Grid.ofRows
private theorem box26397_1_gram12_left_eq : splitChild? row26397Orientation.signs box26397_1_gram12_run0 0 0 4 7 (-133334497181353) false = box26397_1_gram12_left := by decide +kernel

private def box26397_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram12_run0 0 0 4 7 (-133334497181353) true).map Grid.toRows)
private def box26397_1_gram12_right : Option (Grid 12) := box26397_1_gram12_rightRows.map Grid.ofRows
private theorem box26397_1_gram12_right_eq : splitChild? row26397Orientation.signs box26397_1_gram12_run0 0 0 4 7 (-133334497181353) true = box26397_1_gram12_right := by decide +kernel

private def box26397_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram12_left.bind (run row26397Orientation.signs 14 0x90729042704270329261325132412140213032957394967492747642))).map Grid.toRows)
private def box26397_1_gram13_run0 : Option (Grid 12) := box26397_1_gram13_run0Rows.map Grid.ofRows
private theorem box26397_1_gram13_run0_eq : (box26397_1_gram12_left.bind (run row26397Orientation.signs 14 0x90729042704270329261325132412140213032957394967492747642)) = box26397_1_gram13_run0 := by decide +kernel

private theorem box26397_1_gram13_run : box26397_1_gram12_left.bind (run row26397Orientation.signs 14 0x90729042704270329261325132412140213032957394967492747642) = box26397_1_gram13_run0 :=
  box26397_1_gram13_run0_eq

def box26397_1_gram13 : Tree 12 := .close 14 0x90729042704270329261325132412140213032957394967492747642
private theorem box26397_1_gram13_checked : box26397_1_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram13_run (by decide +kernel)

private def box26397_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram12_right.bind (run row26397Orientation.signs 14 0x43213240214021303210219492539132213032105293213032959274))).map Grid.toRows)
private def box26397_1_gram14_run0 : Option (Grid 12) := box26397_1_gram14_run0Rows.map Grid.ofRows
private theorem box26397_1_gram14_run0_eq : (box26397_1_gram12_right.bind (run row26397Orientation.signs 14 0x43213240214021303210219492539132213032105293213032959274)) = box26397_1_gram14_run0 := by decide +kernel

private theorem box26397_1_gram14_run : box26397_1_gram12_right.bind (run row26397Orientation.signs 14 0x43213240214021303210219492539132213032105293213032959274) = box26397_1_gram14_run0 :=
  box26397_1_gram14_run0_eq

def box26397_1_gram14 : Tree 12 := .close 14 0x43213240214021303210219492539132213032105293213032959274
private theorem box26397_1_gram14_checked : box26397_1_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram14_run (by decide +kernel)

def box26397_1_gram12 : Tree 12 := .split 2 0x52939274 4 7 (-133334497181353) box26397_1_gram13 box26397_1_gram14
private theorem box26397_1_gram12_checked : box26397_1_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram12_run box26397_1_gram12_left_eq box26397_1_gram12_right_eq box26397_1_gram13_checked box26397_1_gram14_checked

private def box26397_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram11_right.bind (run row26397Orientation.signs 7 0x9074907270427032324142312140))).map Grid.toRows)
private def box26397_1_gram15_run0 : Option (Grid 12) := box26397_1_gram15_run0Rows.map Grid.ofRows
private theorem box26397_1_gram15_run0_eq : (box26397_1_gram11_right.bind (run row26397Orientation.signs 7 0x9074907270427032324142312140)) = box26397_1_gram15_run0 := by decide +kernel

private theorem box26397_1_gram15_run : box26397_1_gram11_right.bind (run row26397Orientation.signs 7 0x9074907270427032324142312140) = box26397_1_gram15_run0 :=
  box26397_1_gram15_run0_eq

def box26397_1_gram15 : Tree 12 := .close 7 0x9074907270427032324142312140
private theorem box26397_1_gram15_checked : box26397_1_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram15_run (by decide +kernel)

def box26397_1_gram11 : Tree 12 := .split 1 0x9274 2 4 (-61894771163095) box26397_1_gram12 box26397_1_gram15
private theorem box26397_1_gram11_checked : box26397_1_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram11_run box26397_1_gram11_left_eq box26397_1_gram11_right_eq box26397_1_gram12_checked box26397_1_gram15_checked

def box26397_1_gram9 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box26397_1_gram10 box26397_1_gram11
private theorem box26397_1_gram9_checked : box26397_1_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram9_run box26397_1_gram9_left_eq box26397_1_gram9_right_eq box26397_1_gram10_checked box26397_1_gram11_checked

def box26397_1_gram1 : Tree 12 := .split 0 0x0 2 4 (-109108808096549) box26397_1_gram2 box26397_1_gram9
private theorem box26397_1_gram1_checked : box26397_1_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram1_run box26397_1_gram1_left_eq box26397_1_gram1_right_eq box26397_1_gram2_checked box26397_1_gram9_checked

private theorem box26397_1_gram16_run : box26397_1_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram0_right

private def box26397_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_right 0 0 2 4 (-109108808096549) false).map Grid.toRows)
private def box26397_1_gram16_left : Option (Grid 12) := box26397_1_gram16_leftRows.map Grid.ofRows
private theorem box26397_1_gram16_left_eq : splitChild? row26397Orientation.signs box26397_1_gram0_right 0 0 2 4 (-109108808096549) false = box26397_1_gram16_left := by decide +kernel

private def box26397_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram0_right 0 0 2 4 (-109108808096549) true).map Grid.toRows)
private def box26397_1_gram16_right : Option (Grid 12) := box26397_1_gram16_rightRows.map Grid.ofRows
private theorem box26397_1_gram16_right_eq : splitChild? row26397Orientation.signs box26397_1_gram0_right 0 0 2 4 (-109108808096549) true = box26397_1_gram16_right := by decide +kernel

private def box26397_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram16_left.bind (run row26397Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26397_1_gram17_run0 : Option (Grid 12) := box26397_1_gram17_run0Rows.map Grid.ofRows
private theorem box26397_1_gram17_run0_eq : (box26397_1_gram16_left.bind (run row26397Orientation.signs 1 0x2140)) = box26397_1_gram17_run0 := by decide +kernel

private theorem box26397_1_gram17_run : box26397_1_gram16_left.bind (run row26397Orientation.signs 1 0x2140) = box26397_1_gram17_run0 :=
  box26397_1_gram17_run0_eq

private def box26397_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box26397_1_gram17_left : Option (Grid 12) := box26397_1_gram17_leftRows.map Grid.ofRows
private theorem box26397_1_gram17_left_eq : splitChild? row26397Orientation.signs box26397_1_gram17_run0 0 0 4 7 (-62142239410325) false = box26397_1_gram17_left := by decide +kernel

private def box26397_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box26397_1_gram17_right : Option (Grid 12) := box26397_1_gram17_rightRows.map Grid.ofRows
private theorem box26397_1_gram17_right_eq : splitChild? row26397Orientation.signs box26397_1_gram17_run0 0 0 4 7 (-62142239410325) true = box26397_1_gram17_right := by decide +kernel

private theorem box26397_1_gram18_run : box26397_1_gram17_left.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram17_left :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram17_left

private def box26397_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_left 0 0 2 4 (-149824200708787) false).map Grid.toRows)
private def box26397_1_gram18_left : Option (Grid 12) := box26397_1_gram18_leftRows.map Grid.ofRows
private theorem box26397_1_gram18_left_eq : splitChild? row26397Orientation.signs box26397_1_gram17_left 0 0 2 4 (-149824200708787) false = box26397_1_gram18_left := by decide +kernel

private def box26397_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_left 0 0 2 4 (-149824200708787) true).map Grid.toRows)
private def box26397_1_gram18_right : Option (Grid 12) := box26397_1_gram18_rightRows.map Grid.ofRows
private theorem box26397_1_gram18_right_eq : splitChild? row26397Orientation.signs box26397_1_gram17_left 0 0 2 4 (-149824200708787) true = box26397_1_gram18_right := by decide +kernel

private def box26397_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram18_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_1_gram19_run0 : Option (Grid 12) := box26397_1_gram19_run0Rows.map Grid.ofRows
private theorem box26397_1_gram19_run0_eq : (box26397_1_gram18_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_1_gram19_run0 := by decide +kernel

private theorem box26397_1_gram19_run : box26397_1_gram18_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_1_gram19_run0 :=
  box26397_1_gram19_run0_eq

def box26397_1_gram19 : Tree 12 := .close 1 0x4120
private theorem box26397_1_gram19_checked : box26397_1_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram19_run (by decide +kernel)

private def box26397_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram18_right.bind (run row26397Orientation.signs 3 0x609496747642))).map Grid.toRows)
private def box26397_1_gram20_run0 : Option (Grid 12) := box26397_1_gram20_run0Rows.map Grid.ofRows
private theorem box26397_1_gram20_run0_eq : (box26397_1_gram18_right.bind (run row26397Orientation.signs 3 0x609496747642)) = box26397_1_gram20_run0 := by decide +kernel

private theorem box26397_1_gram20_run : box26397_1_gram18_right.bind (run row26397Orientation.signs 3 0x609496747642) = box26397_1_gram20_run0 :=
  box26397_1_gram20_run0_eq

private def box26397_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram20_run0 0 0 4 7 (-85872992000668) false).map Grid.toRows)
private def box26397_1_gram20_left : Option (Grid 12) := box26397_1_gram20_leftRows.map Grid.ofRows
private theorem box26397_1_gram20_left_eq : splitChild? row26397Orientation.signs box26397_1_gram20_run0 0 0 4 7 (-85872992000668) false = box26397_1_gram20_left := by decide +kernel

private def box26397_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram20_run0 0 0 4 7 (-85872992000668) true).map Grid.toRows)
private def box26397_1_gram20_right : Option (Grid 12) := box26397_1_gram20_rightRows.map Grid.ofRows
private theorem box26397_1_gram20_right_eq : splitChild? row26397Orientation.signs box26397_1_gram20_run0 0 0 4 7 (-85872992000668) true = box26397_1_gram20_right := by decide +kernel

private def box26397_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram20_left.bind (run row26397Orientation.signs 16 0x709490725461b165719470949164906465936340639460949674927470627642))).map Grid.toRows)
private def box26397_1_gram21_run0 : Option (Grid 12) := box26397_1_gram21_run0Rows.map Grid.ofRows
private theorem box26397_1_gram21_run0_eq : (box26397_1_gram20_left.bind (run row26397Orientation.signs 16 0x709490725461b165719470949164906465936340639460949674927470627642)) = box26397_1_gram21_run0 := by decide +kernel

private theorem box26397_1_gram21_run : box26397_1_gram20_left.bind (run row26397Orientation.signs 16 0x709490725461b165719470949164906465936340639460949674927470627642) = box26397_1_gram21_run0 :=
  box26397_1_gram21_run0_eq

private def box26397_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram21_run0 0 0 2 4 (-129466504402668) false).map Grid.toRows)
private def box26397_1_gram21_left : Option (Grid 12) := box26397_1_gram21_leftRows.map Grid.ofRows
private theorem box26397_1_gram21_left_eq : splitChild? row26397Orientation.signs box26397_1_gram21_run0 0 0 2 4 (-129466504402668) false = box26397_1_gram21_left := by decide +kernel

private def box26397_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram21_run0 0 0 2 4 (-129466504402668) true).map Grid.toRows)
private def box26397_1_gram21_right : Option (Grid 12) := box26397_1_gram21_rightRows.map Grid.ofRows
private theorem box26397_1_gram21_right_eq : splitChild? row26397Orientation.signs box26397_1_gram21_run0 0 0 2 4 (-129466504402668) true = box26397_1_gram21_right := by decide +kernel

private def box26397_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram21_left.bind (run row26397Orientation.signs 11 0x21b55293b251b1769274716452937642b26132402140))).map Grid.toRows)
private def box26397_1_gram22_run0 : Option (Grid 12) := box26397_1_gram22_run0Rows.map Grid.ofRows
private theorem box26397_1_gram22_run0_eq : (box26397_1_gram21_left.bind (run row26397Orientation.signs 11 0x21b55293b251b1769274716452937642b26132402140)) = box26397_1_gram22_run0 := by decide +kernel

private theorem box26397_1_gram22_run : box26397_1_gram21_left.bind (run row26397Orientation.signs 11 0x21b55293b251b1769274716452937642b26132402140) = box26397_1_gram22_run0 :=
  box26397_1_gram22_run0_eq

def box26397_1_gram22 : Tree 12 := .close 11 0x21b55293b251b1769274716452937642b26132402140
private theorem box26397_1_gram22_checked : box26397_1_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram22_run (by decide +kernel)

private def box26397_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram21_right.bind (run row26397Orientation.signs 29 0xb796b97696b5b9746593b962b4626342953265b1b271b95195403240914071402140712054103210b17621945094967492749074716476427042))).map Grid.toRows)
private def box26397_1_gram23_run0 : Option (Grid 12) := box26397_1_gram23_run0Rows.map Grid.ofRows
private theorem box26397_1_gram23_run0_eq : (box26397_1_gram21_right.bind (run row26397Orientation.signs 29 0xb796b97696b5b9746593b962b4626342953265b1b271b95195403240914071402140712054103210b17621945094967492749074716476427042)) = box26397_1_gram23_run0 := by decide +kernel

private theorem box26397_1_gram23_run : box26397_1_gram21_right.bind (run row26397Orientation.signs 29 0xb796b97696b5b9746593b962b4626342953265b1b271b95195403240914071402140712054103210b17621945094967492749074716476427042) = box26397_1_gram23_run0 :=
  box26397_1_gram23_run0_eq

def box26397_1_gram23 : Tree 12 := .close 29 0xb796b97696b5b9746593b962b4626342953265b1b271b95195403240914071402140712054103210b17621945094967492749074716476427042
private theorem box26397_1_gram23_checked : box26397_1_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram23_run (by decide +kernel)

def box26397_1_gram21 : Tree 12 := .split 16 0x709490725461b165719470949164906465936340639460949674927470627642 2 4 (-129466504402668) box26397_1_gram22 box26397_1_gram23
private theorem box26397_1_gram21_checked : box26397_1_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram21_run box26397_1_gram21_left_eq box26397_1_gram21_right_eq box26397_1_gram22_checked box26397_1_gram23_checked

private def box26397_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram20_right.bind (run row26397Orientation.signs 15 0x713070949072709490727096736490726394719460949674927476427042))).map Grid.toRows)
private def box26397_1_gram24_run0 : Option (Grid 12) := box26397_1_gram24_run0Rows.map Grid.ofRows
private theorem box26397_1_gram24_run0_eq : (box26397_1_gram20_right.bind (run row26397Orientation.signs 15 0x713070949072709490727096736490726394719460949674927476427042)) = box26397_1_gram24_run0 := by decide +kernel

private theorem box26397_1_gram24_run : box26397_1_gram20_right.bind (run row26397Orientation.signs 15 0x713070949072709490727096736490726394719460949674927476427042) = box26397_1_gram24_run0 :=
  box26397_1_gram24_run0_eq

private def box26397_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram24_run0 0 0 2 4 (-129466504402668) false).map Grid.toRows)
private def box26397_1_gram24_left : Option (Grid 12) := box26397_1_gram24_leftRows.map Grid.ofRows
private theorem box26397_1_gram24_left_eq : splitChild? row26397Orientation.signs box26397_1_gram24_run0 0 0 2 4 (-129466504402668) false = box26397_1_gram24_left := by decide +kernel

private def box26397_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram24_run0 0 0 2 4 (-129466504402668) true).map Grid.toRows)
private def box26397_1_gram24_right : Option (Grid 12) := box26397_1_gram24_rightRows.map Grid.ofRows
private theorem box26397_1_gram24_right_eq : splitChild? row26397Orientation.signs box26397_1_gram24_run0 0 0 2 4 (-129466504402668) true = box26397_1_gram24_right := by decide +kernel

private def box26397_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram24_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642))).map Grid.toRows)
private def box26397_1_gram25_run0 : Option (Grid 12) := box26397_1_gram25_run0Rows.map Grid.ofRows
private theorem box26397_1_gram25_run0_eq : (box26397_1_gram24_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642)) = box26397_1_gram25_run0 := by decide +kernel

private theorem box26397_1_gram25_run : box26397_1_gram24_left.bind (run row26397Orientation.signs 5 0x61b565936340b1767642) = box26397_1_gram25_run0 :=
  box26397_1_gram25_run0_eq

def box26397_1_gram25 : Tree 12 := .close 5 0x61b565936340b1767642
private theorem box26397_1_gram25_checked : box26397_1_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram25_run (by decide +kernel)

private def box26397_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram24_right.bind (run row26397Orientation.signs 14 0x60416021214021b661b5b165b27465936340b476b176639496747642))).map Grid.toRows)
private def box26397_1_gram26_run0 : Option (Grid 12) := box26397_1_gram26_run0Rows.map Grid.ofRows
private theorem box26397_1_gram26_run0_eq : (box26397_1_gram24_right.bind (run row26397Orientation.signs 14 0x60416021214021b661b5b165b27465936340b476b176639496747642)) = box26397_1_gram26_run0 := by decide +kernel

private theorem box26397_1_gram26_run : box26397_1_gram24_right.bind (run row26397Orientation.signs 14 0x60416021214021b661b5b165b27465936340b476b176639496747642) = box26397_1_gram26_run0 :=
  box26397_1_gram26_run0_eq

def box26397_1_gram26 : Tree 12 := .close 14 0x60416021214021b661b5b165b27465936340b476b176639496747642
private theorem box26397_1_gram26_checked : box26397_1_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram26_run (by decide +kernel)

def box26397_1_gram24 : Tree 12 := .split 15 0x713070949072709490727096736490726394719460949674927476427042 2 4 (-129466504402668) box26397_1_gram25 box26397_1_gram26
private theorem box26397_1_gram24_checked : box26397_1_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram24_run box26397_1_gram24_left_eq box26397_1_gram24_right_eq box26397_1_gram25_checked box26397_1_gram26_checked

def box26397_1_gram20 : Tree 12 := .split 3 0x609496747642 4 7 (-85872992000668) box26397_1_gram21 box26397_1_gram24
private theorem box26397_1_gram20_checked : box26397_1_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram20_run box26397_1_gram20_left_eq box26397_1_gram20_right_eq box26397_1_gram21_checked box26397_1_gram24_checked

def box26397_1_gram18 : Tree 12 := .split 0 0x0 2 4 (-149824200708787) box26397_1_gram19 box26397_1_gram20
private theorem box26397_1_gram18_checked : box26397_1_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram18_run box26397_1_gram18_left_eq box26397_1_gram18_right_eq box26397_1_gram19_checked box26397_1_gram20_checked

private theorem box26397_1_gram27_run : box26397_1_gram17_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram17_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram17_right

private def box26397_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_right 0 0 2 4 (-149824200708787) false).map Grid.toRows)
private def box26397_1_gram27_left : Option (Grid 12) := box26397_1_gram27_leftRows.map Grid.ofRows
private theorem box26397_1_gram27_left_eq : splitChild? row26397Orientation.signs box26397_1_gram17_right 0 0 2 4 (-149824200708787) false = box26397_1_gram27_left := by decide +kernel

private def box26397_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram17_right 0 0 2 4 (-149824200708787) true).map Grid.toRows)
private def box26397_1_gram27_right : Option (Grid 12) := box26397_1_gram27_rightRows.map Grid.ofRows
private theorem box26397_1_gram27_right_eq : splitChild? row26397Orientation.signs box26397_1_gram17_right 0 0 2 4 (-149824200708787) true = box26397_1_gram27_right := by decide +kernel

private def box26397_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram27_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_1_gram28_run0 : Option (Grid 12) := box26397_1_gram28_run0Rows.map Grid.ofRows
private theorem box26397_1_gram28_run0_eq : (box26397_1_gram27_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_1_gram28_run0 := by decide +kernel

private theorem box26397_1_gram28_run : box26397_1_gram27_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_1_gram28_run0 :=
  box26397_1_gram28_run0_eq

def box26397_1_gram28 : Tree 12 := .close 1 0x4120
private theorem box26397_1_gram28_checked : box26397_1_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram28_run (by decide +kernel)

private def box26397_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram27_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642))).map Grid.toRows)
private def box26397_1_gram29_run0 : Option (Grid 12) := box26397_1_gram29_run0Rows.map Grid.ofRows
private theorem box26397_1_gram29_run0_eq : (box26397_1_gram27_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642)) = box26397_1_gram29_run0 := by decide +kernel

private theorem box26397_1_gram29_run : box26397_1_gram27_right.bind (run row26397Orientation.signs 4 0xb064b043b4767642) = box26397_1_gram29_run0 :=
  box26397_1_gram29_run0_eq

private def box26397_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram29_run0 0 0 4 7 (-38411486819983) false).map Grid.toRows)
private def box26397_1_gram29_left : Option (Grid 12) := box26397_1_gram29_leftRows.map Grid.ofRows
private theorem box26397_1_gram29_left_eq : splitChild? row26397Orientation.signs box26397_1_gram29_run0 0 0 4 7 (-38411486819983) false = box26397_1_gram29_left := by decide +kernel

private def box26397_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram29_run0 0 0 4 7 (-38411486819983) true).map Grid.toRows)
private def box26397_1_gram29_right : Option (Grid 12) := box26397_1_gram29_rightRows.map Grid.ofRows
private theorem box26397_1_gram29_right_eq : splitChild? row26397Orientation.signs box26397_1_gram29_run0 0 0 4 7 (-38411486819983) true = box26397_1_gram29_right := by decide +kernel

private def box26397_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram29_left.bind (run row26397Orientation.signs 22 0xb094b974b953b043b9a5b395ba83ba539072b340b9a570b4b074b964ba83b043b340b47696749274b0747642))).map Grid.toRows)
private def box26397_1_gram30_run0 : Option (Grid 12) := box26397_1_gram30_run0Rows.map Grid.ofRows
private theorem box26397_1_gram30_run0_eq : (box26397_1_gram29_left.bind (run row26397Orientation.signs 22 0xb094b974b953b043b9a5b395ba83ba539072b340b9a570b4b074b964ba83b043b340b47696749274b0747642)) = box26397_1_gram30_run0 := by decide +kernel

private theorem box26397_1_gram30_run : box26397_1_gram29_left.bind (run row26397Orientation.signs 22 0xb094b974b953b043b9a5b395ba83ba539072b340b9a570b4b074b964ba83b043b340b47696749274b0747642) = box26397_1_gram30_run0 :=
  box26397_1_gram30_run0_eq

def box26397_1_gram30 : Tree 12 := .close 22 0xb094b974b953b043b9a5b395ba83ba539072b340b9a570b4b074b964ba83b043b340b47696749274b0747642
private theorem box26397_1_gram30_checked : box26397_1_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram30_run (by decide +kernel)

private def box26397_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram29_right.bind (run row26397Orientation.signs 17 0xb094b953b043b940b3a8b9a5b964ba53b04390729642b340b47670b49274b0747642))).map Grid.toRows)
private def box26397_1_gram31_run0 : Option (Grid 12) := box26397_1_gram31_run0Rows.map Grid.ofRows
private theorem box26397_1_gram31_run0_eq : (box26397_1_gram29_right.bind (run row26397Orientation.signs 17 0xb094b953b043b940b3a8b9a5b964ba53b04390729642b340b47670b49274b0747642)) = box26397_1_gram31_run0 := by decide +kernel

private theorem box26397_1_gram31_run : box26397_1_gram29_right.bind (run row26397Orientation.signs 17 0xb094b953b043b940b3a8b9a5b964ba53b04390729642b340b47670b49274b0747642) = box26397_1_gram31_run0 :=
  box26397_1_gram31_run0_eq

def box26397_1_gram31 : Tree 12 := .close 17 0xb094b953b043b940b3a8b9a5b964ba53b04390729642b340b47670b49274b0747642
private theorem box26397_1_gram31_checked : box26397_1_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram31_run (by decide +kernel)

def box26397_1_gram29 : Tree 12 := .split 4 0xb064b043b4767642 4 7 (-38411486819983) box26397_1_gram30 box26397_1_gram31
private theorem box26397_1_gram29_checked : box26397_1_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram29_run box26397_1_gram29_left_eq box26397_1_gram29_right_eq box26397_1_gram30_checked box26397_1_gram31_checked

def box26397_1_gram27 : Tree 12 := .split 0 0x0 2 4 (-149824200708787) box26397_1_gram28 box26397_1_gram29
private theorem box26397_1_gram27_checked : box26397_1_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram27_run box26397_1_gram27_left_eq box26397_1_gram27_right_eq box26397_1_gram28_checked box26397_1_gram29_checked

def box26397_1_gram17 : Tree 12 := .split 1 0x2140 4 7 (-62142239410325) box26397_1_gram18 box26397_1_gram27
private theorem box26397_1_gram17_checked : box26397_1_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram17_run box26397_1_gram17_left_eq box26397_1_gram17_right_eq box26397_1_gram18_checked box26397_1_gram27_checked

private theorem box26397_1_gram32_run : box26397_1_gram16_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram16_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram16_right

private def box26397_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram16_right 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box26397_1_gram32_left : Option (Grid 12) := box26397_1_gram32_leftRows.map Grid.ofRows
private theorem box26397_1_gram32_left_eq : splitChild? row26397Orientation.signs box26397_1_gram16_right 0 0 4 7 (-62142239410325) false = box26397_1_gram32_left := by decide +kernel

private def box26397_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram16_right 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box26397_1_gram32_right : Option (Grid 12) := box26397_1_gram32_rightRows.map Grid.ofRows
private theorem box26397_1_gram32_right_eq : splitChild? row26397Orientation.signs box26397_1_gram16_right 0 0 4 7 (-62142239410325) true = box26397_1_gram32_right := by decide +kernel

private def box26397_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram32_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_1_gram33_run0 : Option (Grid 12) := box26397_1_gram33_run0Rows.map Grid.ofRows
private theorem box26397_1_gram33_run0_eq : (box26397_1_gram32_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_1_gram33_run0 := by decide +kernel

private theorem box26397_1_gram33_run : box26397_1_gram32_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_1_gram33_run0 :=
  box26397_1_gram33_run0_eq

private def box26397_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram33_run0 0 0 2 4 (-61894771163095) false).map Grid.toRows)
private def box26397_1_gram33_left : Option (Grid 12) := box26397_1_gram33_leftRows.map Grid.ofRows
private theorem box26397_1_gram33_left_eq : splitChild? row26397Orientation.signs box26397_1_gram33_run0 0 0 2 4 (-61894771163095) false = box26397_1_gram33_left := by decide +kernel

private def box26397_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram33_run0 0 0 2 4 (-61894771163095) true).map Grid.toRows)
private def box26397_1_gram33_right : Option (Grid 12) := box26397_1_gram33_rightRows.map Grid.ofRows
private theorem box26397_1_gram33_right_eq : splitChild? row26397Orientation.signs box26397_1_gram33_run0 0 0 2 4 (-61894771163095) true = box26397_1_gram33_right := by decide +kernel

private theorem box26397_1_gram34_run : box26397_1_gram33_left.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram33_left :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram33_left

private def box26397_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram33_left 0 0 4 7 (-85872992000668) false).map Grid.toRows)
private def box26397_1_gram34_left : Option (Grid 12) := box26397_1_gram34_leftRows.map Grid.ofRows
private theorem box26397_1_gram34_left_eq : splitChild? row26397Orientation.signs box26397_1_gram33_left 0 0 4 7 (-85872992000668) false = box26397_1_gram34_left := by decide +kernel

private def box26397_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram33_left 0 0 4 7 (-85872992000668) true).map Grid.toRows)
private def box26397_1_gram34_right : Option (Grid 12) := box26397_1_gram34_rightRows.map Grid.ofRows
private theorem box26397_1_gram34_right_eq : splitChild? row26397Orientation.signs box26397_1_gram33_left 0 0 4 7 (-85872992000668) true = box26397_1_gram34_right := by decide +kernel

private def box26397_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram34_left.bind (run row26397Orientation.signs 6 0x609291649064967492747642))).map Grid.toRows)
private def box26397_1_gram35_run0 : Option (Grid 12) := box26397_1_gram35_run0Rows.map Grid.ofRows
private theorem box26397_1_gram35_run0_eq : (box26397_1_gram34_left.bind (run row26397Orientation.signs 6 0x609291649064967492747642)) = box26397_1_gram35_run0 := by decide +kernel

private theorem box26397_1_gram35_run : box26397_1_gram34_left.bind (run row26397Orientation.signs 6 0x609291649064967492747642) = box26397_1_gram35_run0 :=
  box26397_1_gram35_run0_eq

private def box26397_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram35_run0 0 0 2 4 (-85501789629822) false).map Grid.toRows)
private def box26397_1_gram35_left : Option (Grid 12) := box26397_1_gram35_leftRows.map Grid.ofRows
private theorem box26397_1_gram35_left_eq : splitChild? row26397Orientation.signs box26397_1_gram35_run0 0 0 2 4 (-85501789629822) false = box26397_1_gram35_left := by decide +kernel

private def box26397_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram35_run0 0 0 2 4 (-85501789629822) true).map Grid.toRows)
private def box26397_1_gram35_right : Option (Grid 12) := box26397_1_gram35_rightRows.map Grid.ofRows
private theorem box26397_1_gram35_right_eq : splitChild? row26397Orientation.signs box26397_1_gram35_run0 0 0 2 4 (-85501789629822) true = box26397_1_gram35_right := by decide +kernel

private def box26397_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram35_left.bind (run row26397Orientation.signs 12 0x927492533240742032102194709492747064529390422140))).map Grid.toRows)
private def box26397_1_gram36_run0 : Option (Grid 12) := box26397_1_gram36_run0Rows.map Grid.ofRows
private theorem box26397_1_gram36_run0_eq : (box26397_1_gram35_left.bind (run row26397Orientation.signs 12 0x927492533240742032102194709492747064529390422140)) = box26397_1_gram36_run0 := by decide +kernel

private theorem box26397_1_gram36_run : box26397_1_gram35_left.bind (run row26397Orientation.signs 12 0x927492533240742032102194709492747064529390422140) = box26397_1_gram36_run0 :=
  box26397_1_gram36_run0_eq

def box26397_1_gram36 : Tree 12 := .close 12 0x927492533240742032102194709492747064529390422140
private theorem box26397_1_gram36_checked : box26397_1_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram36_run (by decide +kernel)

private def box26397_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram35_right.bind (run row26397Orientation.signs 3 0x706270426042))).map Grid.toRows)
private def box26397_1_gram37_run0 : Option (Grid 12) := box26397_1_gram37_run0Rows.map Grid.ofRows
private theorem box26397_1_gram37_run0_eq : (box26397_1_gram35_right.bind (run row26397Orientation.signs 3 0x706270426042)) = box26397_1_gram37_run0 := by decide +kernel

private theorem box26397_1_gram37_run : box26397_1_gram35_right.bind (run row26397Orientation.signs 3 0x706270426042) = box26397_1_gram37_run0 :=
  box26397_1_gram37_run0_eq

def box26397_1_gram37 : Tree 12 := .close 3 0x706270426042
private theorem box26397_1_gram37_checked : box26397_1_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram37_run (by decide +kernel)

def box26397_1_gram35 : Tree 12 := .split 6 0x609291649064967492747642 2 4 (-85501789629822) box26397_1_gram36 box26397_1_gram37
private theorem box26397_1_gram35_checked : box26397_1_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram35_run box26397_1_gram35_left_eq box26397_1_gram35_right_eq box26397_1_gram36_checked box26397_1_gram37_checked

private def box26397_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram34_right.bind (run row26397Orientation.signs 5 0x70626094967492747642))).map Grid.toRows)
private def box26397_1_gram38_run0 : Option (Grid 12) := box26397_1_gram38_run0Rows.map Grid.ofRows
private theorem box26397_1_gram38_run0_eq : (box26397_1_gram34_right.bind (run row26397Orientation.signs 5 0x70626094967492747642)) = box26397_1_gram38_run0 := by decide +kernel

private theorem box26397_1_gram38_run : box26397_1_gram34_right.bind (run row26397Orientation.signs 5 0x70626094967492747642) = box26397_1_gram38_run0 :=
  box26397_1_gram38_run0_eq

private def box26397_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram38_run0 0 0 2 4 (-85501789629822) false).map Grid.toRows)
private def box26397_1_gram38_left : Option (Grid 12) := box26397_1_gram38_leftRows.map Grid.ofRows
private theorem box26397_1_gram38_left_eq : splitChild? row26397Orientation.signs box26397_1_gram38_run0 0 0 2 4 (-85501789629822) false = box26397_1_gram38_left := by decide +kernel

private def box26397_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram38_run0 0 0 2 4 (-85501789629822) true).map Grid.toRows)
private def box26397_1_gram38_right : Option (Grid 12) := box26397_1_gram38_rightRows.map Grid.ofRows
private theorem box26397_1_gram38_right_eq : splitChild? row26397Orientation.signs box26397_1_gram38_run0 0 0 2 4 (-85501789629822) true = box26397_1_gram38_right := by decide +kernel

private def box26397_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram38_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042))).map Grid.toRows)
private def box26397_1_gram39_run0 : Option (Grid 12) := box26397_1_gram39_run0Rows.map Grid.ofRows
private theorem box26397_1_gram39_run0_eq : (box26397_1_gram38_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042)) = box26397_1_gram39_run0 := by decide +kernel

private theorem box26397_1_gram39_run : box26397_1_gram38_left.bind (run row26397Orientation.signs 6 0x706460929072764290427042) = box26397_1_gram39_run0 :=
  box26397_1_gram39_run0_eq

def box26397_1_gram39 : Tree 12 := .close 6 0x706460929072764290427042
private theorem box26397_1_gram39_checked : box26397_1_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram39_run (by decide +kernel)

private def box26397_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram38_right.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_1_gram40_run0 : Option (Grid 12) := box26397_1_gram40_run0Rows.map Grid.ofRows
private theorem box26397_1_gram40_run0_eq : (box26397_1_gram38_right.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_1_gram40_run0 := by decide +kernel

private theorem box26397_1_gram40_run : box26397_1_gram38_right.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_1_gram40_run0 :=
  box26397_1_gram40_run0_eq

def box26397_1_gram40 : Tree 12 := .close 3 0x907290427042
private theorem box26397_1_gram40_checked : box26397_1_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram40_run (by decide +kernel)

def box26397_1_gram38 : Tree 12 := .split 5 0x70626094967492747642 2 4 (-85501789629822) box26397_1_gram39 box26397_1_gram40
private theorem box26397_1_gram38_checked : box26397_1_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram38_run box26397_1_gram38_left_eq box26397_1_gram38_right_eq box26397_1_gram39_checked box26397_1_gram40_checked

def box26397_1_gram34 : Tree 12 := .split 0 0x0 4 7 (-85872992000668) box26397_1_gram35 box26397_1_gram38
private theorem box26397_1_gram34_checked : box26397_1_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram34_run box26397_1_gram34_left_eq box26397_1_gram34_right_eq box26397_1_gram35_checked box26397_1_gram38_checked

private def box26397_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram33_right.bind (run row26397Orientation.signs 6 0x709490727042703232412140))).map Grid.toRows)
private def box26397_1_gram41_run0 : Option (Grid 12) := box26397_1_gram41_run0Rows.map Grid.ofRows
private theorem box26397_1_gram41_run0_eq : (box26397_1_gram33_right.bind (run row26397Orientation.signs 6 0x709490727042703232412140)) = box26397_1_gram41_run0 := by decide +kernel

private theorem box26397_1_gram41_run : box26397_1_gram33_right.bind (run row26397Orientation.signs 6 0x709490727042703232412140) = box26397_1_gram41_run0 :=
  box26397_1_gram41_run0_eq

def box26397_1_gram41 : Tree 12 := .close 6 0x709490727042703232412140
private theorem box26397_1_gram41_checked : box26397_1_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram41_run (by decide +kernel)

def box26397_1_gram33 : Tree 12 := .split 1 0x9274 2 4 (-61894771163095) box26397_1_gram34 box26397_1_gram41
private theorem box26397_1_gram33_checked : box26397_1_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram33_run box26397_1_gram33_left_eq box26397_1_gram33_right_eq box26397_1_gram34_checked box26397_1_gram41_checked

private theorem box26397_1_gram42_run : box26397_1_gram32_right.bind (run row26397Orientation.signs 0 0x0) = box26397_1_gram32_right :=
  run_from_zero row26397Orientation.signs 0 box26397_1_gram32_right

private def box26397_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram32_right 0 0 2 4 (-61894771163095) false).map Grid.toRows)
private def box26397_1_gram42_left : Option (Grid 12) := box26397_1_gram42_leftRows.map Grid.ofRows
private theorem box26397_1_gram42_left_eq : splitChild? row26397Orientation.signs box26397_1_gram32_right 0 0 2 4 (-61894771163095) false = box26397_1_gram42_left := by decide +kernel

private def box26397_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram32_right 0 0 2 4 (-61894771163095) true).map Grid.toRows)
private def box26397_1_gram42_right : Option (Grid 12) := box26397_1_gram42_rightRows.map Grid.ofRows
private theorem box26397_1_gram42_right_eq : splitChild? row26397Orientation.signs box26397_1_gram32_right 0 0 2 4 (-61894771163095) true = box26397_1_gram42_right := by decide +kernel

private def box26397_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram42_left.bind (run row26397Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26397_1_gram43_run0 : Option (Grid 12) := box26397_1_gram43_run0Rows.map Grid.ofRows
private theorem box26397_1_gram43_run0_eq : (box26397_1_gram42_left.bind (run row26397Orientation.signs 1 0x7042)) = box26397_1_gram43_run0 := by decide +kernel

private theorem box26397_1_gram43_run : box26397_1_gram42_left.bind (run row26397Orientation.signs 1 0x7042) = box26397_1_gram43_run0 :=
  box26397_1_gram43_run0_eq

private def box26397_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram43_run0 0 0 4 7 (-38411486819983) false).map Grid.toRows)
private def box26397_1_gram43_left : Option (Grid 12) := box26397_1_gram43_leftRows.map Grid.ofRows
private theorem box26397_1_gram43_left_eq : splitChild? row26397Orientation.signs box26397_1_gram43_run0 0 0 4 7 (-38411486819983) false = box26397_1_gram43_left := by decide +kernel

private def box26397_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_1_gram43_run0 0 0 4 7 (-38411486819983) true).map Grid.toRows)
private def box26397_1_gram43_right : Option (Grid 12) := box26397_1_gram43_rightRows.map Grid.ofRows
private theorem box26397_1_gram43_right_eq : splitChild? row26397Orientation.signs box26397_1_gram43_run0 0 0 4 7 (-38411486819983) true = box26397_1_gram43_right := by decide +kernel

private def box26397_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram43_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042))).map Grid.toRows)
private def box26397_1_gram44_run0 : Option (Grid 12) := box26397_1_gram44_run0Rows.map Grid.ofRows
private theorem box26397_1_gram44_run0_eq : (box26397_1_gram43_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042)) = box26397_1_gram44_run0 := by decide +kernel

private theorem box26397_1_gram44_run : box26397_1_gram43_left.bind (run row26397Orientation.signs 9 0x906296406094967492749074607476427042) = box26397_1_gram44_run0 :=
  box26397_1_gram44_run0_eq

def box26397_1_gram44 : Tree 12 := .close 9 0x906296406094967492749074607476427042
private theorem box26397_1_gram44_checked : box26397_1_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_1_gram44_run (by decide +kernel)

private def box26397_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram43_right.bind (run row26397Orientation.signs 21 0xba73ba53b7817341b3407340b1407140b43071b870b8b174b074a79371407130b4767194764270427340))).map Grid.toRows)
private def box26397_1_gram45_run0 : Option (Grid 12) := box26397_1_gram45_run0Rows.map Grid.ofRows
private theorem box26397_1_gram45_run0_eq : (box26397_1_gram43_right.bind (run row26397Orientation.signs 21 0xba73ba53b7817341b3407340b1407140b43071b870b8b174b074a79371407130b4767194764270427340)) = box26397_1_gram45_run0 := by decide +kernel

private theorem box26397_1_gram45_run : box26397_1_gram43_right.bind (run row26397Orientation.signs 21 0xba73ba53b7817341b3407340b1407140b43071b870b8b174b074a79371407130b4767194764270427340) = box26397_1_gram45_run0 :=
  box26397_1_gram45_run0_eq

def box26397_1_gram45 : Tree 12 := .close 21 0xba73ba53b7817341b3407340b1407140b43071b870b8b174b074a79371407130b4767194764270427340
private theorem box26397_1_gram45_checked : box26397_1_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram45_run (by decide +kernel)

def box26397_1_gram43 : Tree 12 := .split 1 0x7042 4 7 (-38411486819983) box26397_1_gram44 box26397_1_gram45
private theorem box26397_1_gram43_checked : box26397_1_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_1_gram43_run box26397_1_gram43_left_eq box26397_1_gram43_right_eq box26397_1_gram44_checked box26397_1_gram45_checked

private def box26397_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_1_gram42_right.bind (run row26397Orientation.signs 3 0x321032412140))).map Grid.toRows)
private def box26397_1_gram46_run0 : Option (Grid 12) := box26397_1_gram46_run0Rows.map Grid.ofRows
private theorem box26397_1_gram46_run0_eq : (box26397_1_gram42_right.bind (run row26397Orientation.signs 3 0x321032412140)) = box26397_1_gram46_run0 := by decide +kernel

private theorem box26397_1_gram46_run : box26397_1_gram42_right.bind (run row26397Orientation.signs 3 0x321032412140) = box26397_1_gram46_run0 :=
  box26397_1_gram46_run0_eq

def box26397_1_gram46 : Tree 12 := .close 3 0x321032412140
private theorem box26397_1_gram46_checked : box26397_1_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box26397_1_gram46_run (by decide +kernel)

def box26397_1_gram42 : Tree 12 := .split 0 0x0 2 4 (-61894771163095) box26397_1_gram43 box26397_1_gram46
private theorem box26397_1_gram42_checked : box26397_1_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram42_run box26397_1_gram42_left_eq box26397_1_gram42_right_eq box26397_1_gram43_checked box26397_1_gram46_checked

def box26397_1_gram32 : Tree 12 := .split 0 0x0 4 7 (-62142239410325) box26397_1_gram33 box26397_1_gram42
private theorem box26397_1_gram32_checked : box26397_1_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram32_run box26397_1_gram32_left_eq box26397_1_gram32_right_eq box26397_1_gram33_checked box26397_1_gram42_checked

def box26397_1_gram16 : Tree 12 := .split 0 0x0 2 4 (-109108808096549) box26397_1_gram17 box26397_1_gram32
private theorem box26397_1_gram16_checked : box26397_1_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_1_gram16_run box26397_1_gram16_left_eq box26397_1_gram16_right_eq box26397_1_gram17_checked box26397_1_gram32_checked

def box26397_1_gram0 : Tree 12 := .split 6 0x3210216095a3904352616031 4 7 (-109603744591010) box26397_1_gram1 box26397_1_gram16
private theorem box26397_1_gram0_checked : box26397_1_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_1_start = true :=
  Tree.checkToFrom_split_eq box26397_1_gram0_run box26397_1_gram0_left_eq box26397_1_gram0_right_eq box26397_1_gram1_checked box26397_1_gram16_checked

def box26397_1 : CoherenceTree 12 := .box box26397_1_gram0

theorem box26397_1_checked : box26397_1.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26397_1_gram0)
    box26397_1_start_eq box26397_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

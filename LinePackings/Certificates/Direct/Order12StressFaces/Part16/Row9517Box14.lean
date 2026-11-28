module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9517_14_start : Option (Grid 12) := box9517_14_startRows.map Grid.ofRows
private theorem box9517_14_start_eq : (some (angleStart row9517Pattern row9517Cuts (208959985835573, 209329421742506))) = box9517_14_start := by decide +kernel

private def box9517_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_start.bind (run row9517Orientation.signs 7 0x708340212140b49885b787b35042))).map Grid.toRows)
private def box9517_14_gram0_run0 : Option (Grid 12) := box9517_14_gram0_run0Rows.map Grid.ofRows
private theorem box9517_14_gram0_run0_eq : (box9517_14_start.bind (run row9517Orientation.signs 7 0x708340212140b49885b787b35042)) = box9517_14_gram0_run0 := by decide +kernel

private theorem box9517_14_gram0_run : box9517_14_start.bind (run row9517Orientation.signs 7 0x708340212140b49885b787b35042) = box9517_14_gram0_run0 :=
  box9517_14_gram0_run0_eq

private def box9517_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram0_run0 0 0 6 9 (-121023470286590) false).map Grid.toRows)
private def box9517_14_gram0_left : Option (Grid 12) := box9517_14_gram0_leftRows.map Grid.ofRows
private theorem box9517_14_gram0_left_eq : splitChild? row9517Orientation.signs box9517_14_gram0_run0 0 0 6 9 (-121023470286590) false = box9517_14_gram0_left := by decide +kernel

private def box9517_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram0_run0 0 0 6 9 (-121023470286590) true).map Grid.toRows)
private def box9517_14_gram0_right : Option (Grid 12) := box9517_14_gram0_rightRows.map Grid.ofRows
private theorem box9517_14_gram0_right_eq : splitChild? row9517Orientation.signs box9517_14_gram0_run0 0 0 6 9 (-121023470286590) true = box9517_14_gram0_right := by decide +kernel

private def box9517_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram0_left.bind (run row9517Orientation.signs 32 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a540314380431075a997a540314380431075a997a5ba9240314380431075a9b29697a540314380431075a997a540314380431086b975a997b69264403143804310))).map Grid.toRows)
private def box9517_14_gram1_run0 : Option (Grid 12) := box9517_14_gram1_run0Rows.map Grid.ofRows
private theorem box9517_14_gram1_run0_eq : (box9517_14_gram0_left.bind (run row9517Orientation.signs 32 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a540314380431075a997a540314380431075a997a5ba9240314380431075a9b29697a540314380431075a997a540314380431086b975a997b69264403143804310)) = box9517_14_gram1_run0 := by decide +kernel

private def box9517_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram1_run0.bind (run row9517Orientation.signs 32 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a5))).map Grid.toRows)
private def box9517_14_gram1_run32 : Option (Grid 12) := box9517_14_gram1_run32Rows.map Grid.ofRows
private theorem box9517_14_gram1_run32_eq : (box9517_14_gram1_run0.bind (run row9517Orientation.signs 32 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a5)) = box9517_14_gram1_run32 := by decide +kernel

private def box9517_14_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram1_run32.bind (run row9517Orientation.signs 9 0x92ba75a9b29697a5ba7540314380431092ba))).map Grid.toRows)
private def box9517_14_gram1_run64 : Option (Grid 12) := box9517_14_gram1_run64Rows.map Grid.ofRows
private theorem box9517_14_gram1_run64_eq : (box9517_14_gram1_run32.bind (run row9517Orientation.signs 9 0x92ba75a9b29697a5ba7540314380431092ba)) = box9517_14_gram1_run64 := by decide +kernel

private theorem box9517_14_gram1_run : box9517_14_gram0_left.bind (run row9517Orientation.signs 73 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a540314380431075a997a540314380431075a997a5ba9240314380431075a9b29697a540314380431075a997a540314380431086b975a997b69264403143804310) = box9517_14_gram1_run64 :=
  run_from_eq row9517Orientation.signs 32 41 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a540314380431075a997a540314380431075a997a5ba9240314380431075a9b29697a540314380431075a997a540314380431086b975a997b69264403143804310 box9517_14_gram1_run0_eq (run_from_eq row9517Orientation.signs 32 9 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a5 box9517_14_gram1_run32_eq (box9517_14_gram1_run64_eq))

private def box9517_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram1_run64 0 0 6 9 (-164254817515304) false).map Grid.toRows)
private def box9517_14_gram1_left : Option (Grid 12) := box9517_14_gram1_leftRows.map Grid.ofRows
private theorem box9517_14_gram1_left_eq : splitChild? row9517Orientation.signs box9517_14_gram1_run64 0 0 6 9 (-164254817515304) false = box9517_14_gram1_left := by decide +kernel

private def box9517_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram1_run64 0 0 6 9 (-164254817515304) true).map Grid.toRows)
private def box9517_14_gram1_right : Option (Grid 12) := box9517_14_gram1_rightRows.map Grid.ofRows
private theorem box9517_14_gram1_right_eq : splitChild? row9517Orientation.signs box9517_14_gram1_run64 0 0 6 9 (-164254817515304) true = box9517_14_gram1_right := by decide +kernel

private def box9517_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram1_left.bind (run row9517Orientation.signs 1 0x9062))).map Grid.toRows)
private def box9517_14_gram2_run0 : Option (Grid 12) := box9517_14_gram2_run0Rows.map Grid.ofRows
private theorem box9517_14_gram2_run0_eq : (box9517_14_gram1_left.bind (run row9517Orientation.signs 1 0x9062)) = box9517_14_gram2_run0 := by decide +kernel

private theorem box9517_14_gram2_run : box9517_14_gram1_left.bind (run row9517Orientation.signs 1 0x9062) = box9517_14_gram2_run0 :=
  box9517_14_gram2_run0_eq

def box9517_14_gram2 : Tree 12 := .close 1 0x9062
private theorem box9517_14_gram2_checked : box9517_14_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box9517_14_gram2_run (by decide +kernel)

private def box9517_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram1_right.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92904292ba75a9b09892b6b296b9a597a5ba75b0846084ba92b06290424031431092ba75a9b48792b6b496b29697a5ba75746560849864ba924031438021404310))).map Grid.toRows)
private def box9517_14_gram3_run0 : Option (Grid 12) := box9517_14_gram3_run0Rows.map Grid.ofRows
private theorem box9517_14_gram3_run0_eq : (box9517_14_gram1_right.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92904292ba75a9b09892b6b296b9a597a5ba75b0846084ba92b06290424031431092ba75a9b48792b6b496b29697a5ba75746560849864ba924031438021404310)) = box9517_14_gram3_run0 := by decide +kernel

private def box9517_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram3_run0.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92))).map Grid.toRows)
private def box9517_14_gram3_run32 : Option (Grid 12) := box9517_14_gram3_run32Rows.map Grid.ofRows
private theorem box9517_14_gram3_run32_eq : (box9517_14_gram3_run0.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92)) = box9517_14_gram3_run32 := by decide +kernel

private def box9517_14_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram3_run32.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a5))).map Grid.toRows)
private def box9517_14_gram3_run64 : Option (Grid 12) := box9517_14_gram3_run64Rows.map Grid.ofRows
private theorem box9517_14_gram3_run64_eq : (box9517_14_gram3_run32.bind (run row9517Orientation.signs 32 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a5)) = box9517_14_gram3_run64 := by decide +kernel

private def box9517_14_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram3_run64.bind (run row9517Orientation.signs 18 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba752184))).map Grid.toRows)
private def box9517_14_gram3_run96 : Option (Grid 12) := box9517_14_gram3_run96Rows.map Grid.ofRows
private theorem box9517_14_gram3_run96_eq : (box9517_14_gram3_run64.bind (run row9517Orientation.signs 18 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba752184)) = box9517_14_gram3_run96 := by decide +kernel

private theorem box9517_14_gram3_run : box9517_14_gram1_right.bind (run row9517Orientation.signs 114 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92904292ba75a9b09892b6b296b9a597a5ba75b0846084ba92b06290424031431092ba75a9b48792b6b496b29697a5ba75746560849864ba924031438021404310) = box9517_14_gram3_run96 :=
  run_from_eq row9517Orientation.signs 32 82 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92904292ba75a9b09892b6b296b9a597a5ba75b0846084ba92b06290424031431092ba75a9b48792b6b496b29697a5ba75746560849864ba924031438021404310 box9517_14_gram3_run0_eq (run_from_eq row9517Orientation.signs 32 50 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92 box9517_14_gram3_run32_eq (run_from_eq row9517Orientation.signs 32 18 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a5 box9517_14_gram3_run64_eq (box9517_14_gram3_run96_eq)))

def box9517_14_gram3 : Tree 12 := .close 114 0x4092908240829042804282314031928021308120321082b990b792b6b296b9a5ba7521848143ba924382b062904282909280321082b9b09890b792b6b296b9a597a521847083ba928192b0629042829092ba87b982b975a9b09890b792b6b2969176b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b682b6b296b9a597a5ba757083ba92b062904292ba87b975a9b09890b792b6b296b9a597a5ba75ba92904292ba75a9b09892b6b296b9a597a5ba75b0846084ba92b06290424031431092ba75a9b48792b6b496b29697a5ba75746560849864ba924031438021404310
private theorem box9517_14_gram3_checked : box9517_14_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram3_run (by decide +kernel)

def box9517_14_gram1 : Tree 12 := .split 73 0x92ba75a9b29697a5ba7540314380431092ba75a997a5ba7540314380431075a997a5ba9240314380431075a9b29697a540314380431092ba75a997a540314380431075a997a5ba7540314380431075a997a540314380431075a997a540314380431075a997a5ba9240314380431075a9b29697a540314380431075a997a540314380431086b975a997b69264403143804310 6 9 (-164254817515304) box9517_14_gram2 box9517_14_gram3
private theorem box9517_14_gram1_checked : box9517_14_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_14_gram1_run box9517_14_gram1_left_eq box9517_14_gram1_right_eq box9517_14_gram2_checked box9517_14_gram3_checked

private def box9517_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram0_right.bind (run row9517Orientation.signs 14 0x403143804310403143804031431040314380431065a9403143804310))).map Grid.toRows)
private def box9517_14_gram4_run0 : Option (Grid 12) := box9517_14_gram4_run0Rows.map Grid.ofRows
private theorem box9517_14_gram4_run0_eq : (box9517_14_gram0_right.bind (run row9517Orientation.signs 14 0x403143804310403143804031431040314380431065a9403143804310)) = box9517_14_gram4_run0 := by decide +kernel

private theorem box9517_14_gram4_run : box9517_14_gram0_right.bind (run row9517Orientation.signs 14 0x403143804310403143804031431040314380431065a9403143804310) = box9517_14_gram4_run0 :=
  box9517_14_gram4_run0_eq

private def box9517_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram4_run0 0 0 5 6 (100722609121503) false).map Grid.toRows)
private def box9517_14_gram4_left : Option (Grid 12) := box9517_14_gram4_leftRows.map Grid.ofRows
private theorem box9517_14_gram4_left_eq : splitChild? row9517Orientation.signs box9517_14_gram4_run0 0 0 5 6 (100722609121503) false = box9517_14_gram4_left := by decide +kernel

private def box9517_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram4_run0 0 0 5 6 (100722609121503) true).map Grid.toRows)
private def box9517_14_gram4_right : Option (Grid 12) := box9517_14_gram4_rightRows.map Grid.ofRows
private theorem box9517_14_gram4_right_eq : splitChild? row9517Orientation.signs box9517_14_gram4_run0 0 0 5 6 (100722609121503) true = box9517_14_gram4_right := by decide +kernel

private def box9517_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram4_left.bind (run row9517Orientation.signs 6 0x40314310b265403143802140))).map Grid.toRows)
private def box9517_14_gram5_run0 : Option (Grid 12) := box9517_14_gram5_run0Rows.map Grid.ofRows
private theorem box9517_14_gram5_run0_eq : (box9517_14_gram4_left.bind (run row9517Orientation.signs 6 0x40314310b265403143802140)) = box9517_14_gram5_run0 := by decide +kernel

private theorem box9517_14_gram5_run : box9517_14_gram4_left.bind (run row9517Orientation.signs 6 0x40314310b265403143802140) = box9517_14_gram5_run0 :=
  box9517_14_gram5_run0_eq

private def box9517_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram5_run0 0 0 6 9 (-76870494558632) false).map Grid.toRows)
private def box9517_14_gram5_left : Option (Grid 12) := box9517_14_gram5_leftRows.map Grid.ofRows
private theorem box9517_14_gram5_left_eq : splitChild? row9517Orientation.signs box9517_14_gram5_run0 0 0 6 9 (-76870494558632) false = box9517_14_gram5_left := by decide +kernel

private def box9517_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram5_run0 0 0 6 9 (-76870494558632) true).map Grid.toRows)
private def box9517_14_gram5_right : Option (Grid 12) := box9517_14_gram5_rightRows.map Grid.ofRows
private theorem box9517_14_gram5_right_eq : splitChild? row9517Orientation.signs box9517_14_gram5_run0 0 0 6 9 (-76870494558632) true = box9517_14_gram5_right := by decide +kernel

private theorem box9517_14_gram6_run : box9517_14_gram5_left.bind (run row9517Orientation.signs 0 0x0) = box9517_14_gram5_left :=
  run_from_zero row9517Orientation.signs 0 box9517_14_gram5_left

private def box9517_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram5_left 0 0 5 6 (64750485690106) false).map Grid.toRows)
private def box9517_14_gram6_left : Option (Grid 12) := box9517_14_gram6_leftRows.map Grid.ofRows
private theorem box9517_14_gram6_left_eq : splitChild? row9517Orientation.signs box9517_14_gram5_left 0 0 5 6 (64750485690106) false = box9517_14_gram6_left := by decide +kernel

private def box9517_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram5_left 0 0 5 6 (64750485690106) true).map Grid.toRows)
private def box9517_14_gram6_right : Option (Grid 12) := box9517_14_gram6_rightRows.map Grid.ofRows
private theorem box9517_14_gram6_right_eq : splitChild? row9517Orientation.signs box9517_14_gram5_left 0 0 5 6 (64750485690106) true = box9517_14_gram6_right := by decide +kernel

private def box9517_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram6_left.bind (run row9517Orientation.signs 1 0xb652))).map Grid.toRows)
private def box9517_14_gram7_run0 : Option (Grid 12) := box9517_14_gram7_run0Rows.map Grid.ofRows
private theorem box9517_14_gram7_run0_eq : (box9517_14_gram6_left.bind (run row9517Orientation.signs 1 0xb652)) = box9517_14_gram7_run0 := by decide +kernel

private theorem box9517_14_gram7_run : box9517_14_gram6_left.bind (run row9517Orientation.signs 1 0xb652) = box9517_14_gram7_run0 :=
  box9517_14_gram7_run0_eq

def box9517_14_gram7 : Tree 12 := .close 1 0xb652
private theorem box9517_14_gram7_checked : box9517_14_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_14_gram7_run (by decide +kernel)

private def box9517_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram6_right.bind (run row9517Orientation.signs 2 0xb4877465))).map Grid.toRows)
private def box9517_14_gram8_run0 : Option (Grid 12) := box9517_14_gram8_run0Rows.map Grid.ofRows
private theorem box9517_14_gram8_run0_eq : (box9517_14_gram6_right.bind (run row9517Orientation.signs 2 0xb4877465)) = box9517_14_gram8_run0 := by decide +kernel

private theorem box9517_14_gram8_run : box9517_14_gram6_right.bind (run row9517Orientation.signs 2 0xb4877465) = box9517_14_gram8_run0 :=
  box9517_14_gram8_run0_eq

private def box9517_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram8_run0 0 0 6 9 (-98946982422611) false).map Grid.toRows)
private def box9517_14_gram8_left : Option (Grid 12) := box9517_14_gram8_leftRows.map Grid.ofRows
private theorem box9517_14_gram8_left_eq : splitChild? row9517Orientation.signs box9517_14_gram8_run0 0 0 6 9 (-98946982422611) false = box9517_14_gram8_left := by decide +kernel

private def box9517_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram8_run0 0 0 6 9 (-98946982422611) true).map Grid.toRows)
private def box9517_14_gram8_right : Option (Grid 12) := box9517_14_gram8_rightRows.map Grid.ofRows
private theorem box9517_14_gram8_right_eq : splitChild? row9517Orientation.signs box9517_14_gram8_run0 0 0 6 9 (-98946982422611) true = box9517_14_gram8_right := by decide +kernel

private def box9517_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram8_left.bind (run row9517Orientation.signs 5 0x75a997a586b975a99765))).map Grid.toRows)
private def box9517_14_gram9_run0 : Option (Grid 12) := box9517_14_gram9_run0Rows.map Grid.ofRows
private theorem box9517_14_gram9_run0_eq : (box9517_14_gram8_left.bind (run row9517Orientation.signs 5 0x75a997a586b975a99765)) = box9517_14_gram9_run0 := by decide +kernel

private theorem box9517_14_gram9_run : box9517_14_gram8_left.bind (run row9517Orientation.signs 5 0x75a997a586b975a99765) = box9517_14_gram9_run0 :=
  box9517_14_gram9_run0_eq

private def box9517_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram9_run0 0 0 5 6 (82736547405804) false).map Grid.toRows)
private def box9517_14_gram9_left : Option (Grid 12) := box9517_14_gram9_leftRows.map Grid.ofRows
private theorem box9517_14_gram9_left_eq : splitChild? row9517Orientation.signs box9517_14_gram9_run0 0 0 5 6 (82736547405804) false = box9517_14_gram9_left := by decide +kernel

private def box9517_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram9_run0 0 0 5 6 (82736547405804) true).map Grid.toRows)
private def box9517_14_gram9_right : Option (Grid 12) := box9517_14_gram9_rightRows.map Grid.ofRows
private theorem box9517_14_gram9_right_eq : splitChild? row9517Orientation.signs box9517_14_gram9_run0 0 0 5 6 (82736547405804) true = box9517_14_gram9_right := by decide +kernel

private def box9517_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram9_left.bind (run row9517Orientation.signs 24 0x75a9b9a597a5ba7575a997a5ba9292ba86b975a9b9a597a5ba75ba9275a997a575a997a575a997a575a997a5b2659265))).map Grid.toRows)
private def box9517_14_gram10_run0 : Option (Grid 12) := box9517_14_gram10_run0Rows.map Grid.ofRows
private theorem box9517_14_gram10_run0_eq : (box9517_14_gram9_left.bind (run row9517Orientation.signs 24 0x75a9b9a597a5ba7575a997a5ba9292ba86b975a9b9a597a5ba75ba9275a997a575a997a575a997a575a997a5b2659265)) = box9517_14_gram10_run0 := by decide +kernel

private theorem box9517_14_gram10_run : box9517_14_gram9_left.bind (run row9517Orientation.signs 24 0x75a9b9a597a5ba7575a997a5ba9292ba86b975a9b9a597a5ba75ba9275a997a575a997a575a997a575a997a5b2659265) = box9517_14_gram10_run0 :=
  box9517_14_gram10_run0_eq

private def box9517_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram10_run0 0 0 6 9 (-109985226354601) false).map Grid.toRows)
private def box9517_14_gram10_left : Option (Grid 12) := box9517_14_gram10_leftRows.map Grid.ofRows
private theorem box9517_14_gram10_left_eq : splitChild? row9517Orientation.signs box9517_14_gram10_run0 0 0 6 9 (-109985226354601) false = box9517_14_gram10_left := by decide +kernel

private def box9517_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram10_run0 0 0 6 9 (-109985226354601) true).map Grid.toRows)
private def box9517_14_gram10_right : Option (Grid 12) := box9517_14_gram10_rightRows.map Grid.ofRows
private theorem box9517_14_gram10_right_eq : splitChild? row9517Orientation.signs box9517_14_gram10_run0 0 0 6 9 (-109985226354601) true = box9517_14_gram10_right := by decide +kernel

private def box9517_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram10_left.bind (run row9517Orientation.signs 15 0x40b8b496b9a5ba75ba92b092b062904292ba75a942b6b496ba7597659265))).map Grid.toRows)
private def box9517_14_gram11_run0 : Option (Grid 12) := box9517_14_gram11_run0Rows.map Grid.ofRows
private theorem box9517_14_gram11_run0_eq : (box9517_14_gram10_left.bind (run row9517Orientation.signs 15 0x40b8b496b9a5ba75ba92b092b062904292ba75a942b6b496ba7597659265)) = box9517_14_gram11_run0 := by decide +kernel

private theorem box9517_14_gram11_run : box9517_14_gram10_left.bind (run row9517Orientation.signs 15 0x40b8b496b9a5ba75ba92b092b062904292ba75a942b6b496ba7597659265) = box9517_14_gram11_run0 :=
  box9517_14_gram11_run0_eq

def box9517_14_gram11 : Tree 12 := .close 15 0x40b8b496b9a5ba75ba92b092b062904292ba75a942b6b496ba7597659265
private theorem box9517_14_gram11_checked : box9517_14_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box9517_14_gram11_run (by decide +kernel)

private def box9517_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram10_right.bind (run row9517Orientation.signs 18 0x408280428231403143103210819621844082824186b982b982b642b6b4968196b9659164))).map Grid.toRows)
private def box9517_14_gram12_run0 : Option (Grid 12) := box9517_14_gram12_run0Rows.map Grid.ofRows
private theorem box9517_14_gram12_run0_eq : (box9517_14_gram10_right.bind (run row9517Orientation.signs 18 0x408280428231403143103210819621844082824186b982b982b642b6b4968196b9659164)) = box9517_14_gram12_run0 := by decide +kernel

private theorem box9517_14_gram12_run : box9517_14_gram10_right.bind (run row9517Orientation.signs 18 0x408280428231403143103210819621844082824186b982b982b642b6b4968196b9659164) = box9517_14_gram12_run0 :=
  box9517_14_gram12_run0_eq

def box9517_14_gram12 : Tree 12 := .close 18 0x408280428231403143103210819621844082824186b982b982b642b6b4968196b9659164
private theorem box9517_14_gram12_checked : box9517_14_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram12_run (by decide +kernel)

def box9517_14_gram10 : Tree 12 := .split 24 0x75a9b9a597a5ba7575a997a5ba9292ba86b975a9b9a597a5ba75ba9275a997a575a997a575a997a575a997a5b2659265 6 9 (-109985226354601) box9517_14_gram11 box9517_14_gram12
private theorem box9517_14_gram10_checked : box9517_14_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_14_gram10_run box9517_14_gram10_left_eq box9517_14_gram10_right_eq box9517_14_gram11_checked box9517_14_gram12_checked

private def box9517_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba752184ba92b092b0529042824192ba82b975a942b6b496b9a597a5ba758174ba9292ba75a9b48782b6749697a5ba7597657465b2659265))).map Grid.toRows)
private def box9517_14_gram13_run0 : Option (Grid 12) := box9517_14_gram13_run0Rows.map Grid.ofRows
private theorem box9517_14_gram13_run0_eq : (box9517_14_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba752184ba92b092b0529042824192ba82b975a942b6b496b9a597a5ba758174ba9292ba75a9b48782b6749697a5ba7597657465b2659265)) = box9517_14_gram13_run0 := by decide +kernel

private theorem box9517_14_gram13_run : box9517_14_gram9_right.bind (run row9517Orientation.signs 32 0x421040b8b496b9a5ba752184ba92b092b0529042824192ba82b975a942b6b496b9a597a5ba758174ba9292ba75a9b48782b6749697a5ba7597657465b2659265) = box9517_14_gram13_run0 :=
  box9517_14_gram13_run0_eq

def box9517_14_gram13 : Tree 12 := .close 32 0x421040b8b496b9a5ba752184ba92b092b0529042824192ba82b975a942b6b496b9a597a5ba758174ba9292ba75a9b48782b6749697a5ba7597657465b2659265
private theorem box9517_14_gram13_checked : box9517_14_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram13_run (by decide +kernel)

def box9517_14_gram9 : Tree 12 := .split 5 0x75a997a586b975a99765 5 6 (82736547405804) box9517_14_gram10 box9517_14_gram13
private theorem box9517_14_gram9_checked : box9517_14_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_14_gram9_run box9517_14_gram9_left_eq box9517_14_gram9_right_eq box9517_14_gram10_checked box9517_14_gram13_checked

private def box9517_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram8_right.bind (run row9517Orientation.signs 4 0x819686b986949164))).map Grid.toRows)
private def box9517_14_gram14_run0 : Option (Grid 12) := box9517_14_gram14_run0Rows.map Grid.ofRows
private theorem box9517_14_gram14_run0_eq : (box9517_14_gram8_right.bind (run row9517Orientation.signs 4 0x819686b986949164)) = box9517_14_gram14_run0 := by decide +kernel

private theorem box9517_14_gram14_run : box9517_14_gram8_right.bind (run row9517Orientation.signs 4 0x819686b986949164) = box9517_14_gram14_run0 :=
  box9517_14_gram14_run0_eq

private def box9517_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram14_run0 0 0 5 6 (82736547405804) false).map Grid.toRows)
private def box9517_14_gram14_left : Option (Grid 12) := box9517_14_gram14_leftRows.map Grid.ofRows
private theorem box9517_14_gram14_left_eq : splitChild? row9517Orientation.signs box9517_14_gram14_run0 0 0 5 6 (82736547405804) false = box9517_14_gram14_left := by decide +kernel

private def box9517_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_14_gram14_run0 0 0 5 6 (82736547405804) true).map Grid.toRows)
private def box9517_14_gram14_right : Option (Grid 12) := box9517_14_gram14_rightRows.map Grid.ofRows
private theorem box9517_14_gram14_right_eq : splitChild? row9517Orientation.signs box9517_14_gram14_run0 0 0 5 6 (82736547405804) true = box9517_14_gram14_right := by decide +kernel

private def box9517_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram14_left.bind (run row9517Orientation.signs 15 0x82404210218440834382408282312130321082b6218486b982b6b965b265))).map Grid.toRows)
private def box9517_14_gram15_run0 : Option (Grid 12) := box9517_14_gram15_run0Rows.map Grid.ofRows
private theorem box9517_14_gram15_run0_eq : (box9517_14_gram14_left.bind (run row9517Orientation.signs 15 0x82404210218440834382408282312130321082b6218486b982b6b965b265)) = box9517_14_gram15_run0 := by decide +kernel

private theorem box9517_14_gram15_run : box9517_14_gram14_left.bind (run row9517Orientation.signs 15 0x82404210218440834382408282312130321082b6218486b982b6b965b265) = box9517_14_gram15_run0 :=
  box9517_14_gram15_run0_eq

def box9517_14_gram15 : Tree 12 := .close 15 0x82404210218440834382408282312130321082b6218486b982b6b965b265
private theorem box9517_14_gram15_checked : box9517_14_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box9517_14_gram15_run (by decide +kernel)

private def box9517_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram14_right.bind (run row9517Orientation.signs 31 0x20b660b5b08460844083438250824082b06250628042603282314031213032104365218453626342823121303210218442b6b496b48785b682b67465b265))).map Grid.toRows)
private def box9517_14_gram16_run0 : Option (Grid 12) := box9517_14_gram16_run0Rows.map Grid.ofRows
private theorem box9517_14_gram16_run0_eq : (box9517_14_gram14_right.bind (run row9517Orientation.signs 31 0x20b660b5b08460844083438250824082b06250628042603282314031213032104365218453626342823121303210218442b6b496b48785b682b67465b265)) = box9517_14_gram16_run0 := by decide +kernel

private theorem box9517_14_gram16_run : box9517_14_gram14_right.bind (run row9517Orientation.signs 31 0x20b660b5b08460844083438250824082b06250628042603282314031213032104365218453626342823121303210218442b6b496b48785b682b67465b265) = box9517_14_gram16_run0 :=
  box9517_14_gram16_run0_eq

def box9517_14_gram16 : Tree 12 := .close 31 0x20b660b5b08460844083438250824082b06250628042603282314031213032104365218453626342823121303210218442b6b496b48785b682b67465b265
private theorem box9517_14_gram16_checked : box9517_14_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram16_run (by decide +kernel)

def box9517_14_gram14 : Tree 12 := .split 4 0x819686b986949164 5 6 (82736547405804) box9517_14_gram15 box9517_14_gram16
private theorem box9517_14_gram14_checked : box9517_14_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box9517_14_gram14_run box9517_14_gram14_left_eq box9517_14_gram14_right_eq box9517_14_gram15_checked box9517_14_gram16_checked

def box9517_14_gram8 : Tree 12 := .split 2 0xb4877465 6 9 (-98946982422611) box9517_14_gram9 box9517_14_gram14
private theorem box9517_14_gram8_checked : box9517_14_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box9517_14_gram8_run box9517_14_gram8_left_eq box9517_14_gram8_right_eq box9517_14_gram9_checked box9517_14_gram14_checked

def box9517_14_gram6 : Tree 12 := .split 0 0x0 5 6 (64750485690106) box9517_14_gram7 box9517_14_gram8
private theorem box9517_14_gram6_checked : box9517_14_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_14_gram6_run box9517_14_gram6_left_eq box9517_14_gram6_right_eq box9517_14_gram7_checked box9517_14_gram8_checked

private def box9517_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram5_right.bind (run row9517Orientation.signs 23 0x2084408380434382408282312130321082b642b68196b4869684618421849864816386b9639882b6869493649164))).map Grid.toRows)
private def box9517_14_gram17_run0 : Option (Grid 12) := box9517_14_gram17_run0Rows.map Grid.ofRows
private theorem box9517_14_gram17_run0_eq : (box9517_14_gram5_right.bind (run row9517Orientation.signs 23 0x2084408380434382408282312130321082b642b68196b4869684618421849864816386b9639882b6869493649164)) = box9517_14_gram17_run0 := by decide +kernel

private theorem box9517_14_gram17_run : box9517_14_gram5_right.bind (run row9517Orientation.signs 23 0x2084408380434382408282312130321082b642b68196b4869684618421849864816386b9639882b6869493649164) = box9517_14_gram17_run0 :=
  box9517_14_gram17_run0_eq

def box9517_14_gram17 : Tree 12 := .close 23 0x2084408380434382408282312130321082b642b68196b4869684618421849864816386b9639882b6869493649164
private theorem box9517_14_gram17_checked : box9517_14_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram17_run (by decide +kernel)

def box9517_14_gram5 : Tree 12 := .split 6 0x40314310b265403143802140 6 9 (-76870494558632) box9517_14_gram6 box9517_14_gram17
private theorem box9517_14_gram5_checked : box9517_14_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box9517_14_gram5_run box9517_14_gram5_left_eq box9517_14_gram5_right_eq box9517_14_gram6_checked box9517_14_gram17_checked

private def box9517_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram4_right.bind (run row9517Orientation.signs 32 0x8430431040b8b075b062b2a9608486549254546353626354546353624031438032406354536263424031324092ba54b6ba7543717561403143103210b4877465516460524031438021404310))).map Grid.toRows)
private def box9517_14_gram18_run0 : Option (Grid 12) := box9517_14_gram18_run0Rows.map Grid.ofRows
private theorem box9517_14_gram18_run0_eq : (box9517_14_gram4_right.bind (run row9517Orientation.signs 32 0x8430431040b8b075b062b2a9608486549254546353626354546353624031438032406354536263424031324092ba54b6ba7543717561403143103210b4877465516460524031438021404310)) = box9517_14_gram18_run0 := by decide +kernel

private def box9517_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_14_gram18_run0.bind (run row9517Orientation.signs 6 0x8430431040b8b075b062b2a9))).map Grid.toRows)
private def box9517_14_gram18_run32 : Option (Grid 12) := box9517_14_gram18_run32Rows.map Grid.ofRows
private theorem box9517_14_gram18_run32_eq : (box9517_14_gram18_run0.bind (run row9517Orientation.signs 6 0x8430431040b8b075b062b2a9)) = box9517_14_gram18_run32 := by decide +kernel

private theorem box9517_14_gram18_run : box9517_14_gram4_right.bind (run row9517Orientation.signs 38 0x8430431040b8b075b062b2a9608486549254546353626354546353624031438032406354536263424031324092ba54b6ba7543717561403143103210b4877465516460524031438021404310) = box9517_14_gram18_run32 :=
  run_from_eq row9517Orientation.signs 32 6 0x8430431040b8b075b062b2a9608486549254546353626354546353624031438032406354536263424031324092ba54b6ba7543717561403143103210b4877465516460524031438021404310 box9517_14_gram18_run0_eq (box9517_14_gram18_run32_eq)

def box9517_14_gram18 : Tree 12 := .close 38 0x8430431040b8b075b062b2a9608486549254546353626354546353624031438032406354536263424031324092ba54b6ba7543717561403143103210b4877465516460524031438021404310
private theorem box9517_14_gram18_checked : box9517_14_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box9517_14_gram18_run (by decide +kernel)

def box9517_14_gram4 : Tree 12 := .split 14 0x403143804310403143804031431040314380431065a9403143804310 5 6 (100722609121503) box9517_14_gram5 box9517_14_gram18
private theorem box9517_14_gram4_checked : box9517_14_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_14_gram4_run box9517_14_gram4_left_eq box9517_14_gram4_right_eq box9517_14_gram5_checked box9517_14_gram18_checked

def box9517_14_gram0 : Tree 12 := .split 7 0x708340212140b49885b787b35042 6 9 (-121023470286590) box9517_14_gram1 box9517_14_gram4
private theorem box9517_14_gram0_checked : box9517_14_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_14_start = true :=
  Tree.checkToFrom_split_eq box9517_14_gram0_run box9517_14_gram0_left_eq box9517_14_gram0_right_eq box9517_14_gram1_checked box9517_14_gram4_checked

def box9517_14 : CoherenceTree 12 := .box box9517_14_gram0

theorem box9517_14_checked : box9517_14.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9517_14_gram0)
    box9517_14_start_eq box9517_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

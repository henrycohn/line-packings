module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram840_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_23_gram902_run0 : Option (Grid 12) := box12112_23_gram902_run0Rows.map Grid.ofRows
private theorem box12112_23_gram902_run0_eq : (box12112_23_gram840_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_23_gram902_run0 := by decide +kernel

private theorem box12112_23_gram902_run : box12112_23_gram840_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_23_gram902_run0 :=
  box12112_23_gram902_run0_eq

private def box12112_23_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram902_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram902_left : Option (Grid 12) := box12112_23_gram902_leftRows.map Grid.ofRows
private theorem box12112_23_gram902_left_eq : splitChild? row12112Orientation.signs box12112_23_gram902_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram902_left := by decide +kernel

private def box12112_23_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram902_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram902_right : Option (Grid 12) := box12112_23_gram902_rightRows.map Grid.ofRows
private theorem box12112_23_gram902_right_eq : splitChild? row12112Orientation.signs box12112_23_gram902_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram902_right := by decide +kernel

private def box12112_23_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram902_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_23_gram903_run0 : Option (Grid 12) := box12112_23_gram903_run0Rows.map Grid.ofRows
private theorem box12112_23_gram903_run0_eq : (box12112_23_gram902_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_23_gram903_run0 := by decide +kernel

private theorem box12112_23_gram903_run : box12112_23_gram902_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_23_gram903_run0 :=
  box12112_23_gram903_run0_eq

private def box12112_23_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram903_run0 0 0 2 3 (58090224044426) false).map Grid.toRows)
private def box12112_23_gram903_left : Option (Grid 12) := box12112_23_gram903_leftRows.map Grid.ofRows
private theorem box12112_23_gram903_left_eq : splitChild? row12112Orientation.signs box12112_23_gram903_run0 0 0 2 3 (58090224044426) false = box12112_23_gram903_left := by decide +kernel

private def box12112_23_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram903_run0 0 0 2 3 (58090224044426) true).map Grid.toRows)
private def box12112_23_gram903_right : Option (Grid 12) := box12112_23_gram903_rightRows.map Grid.ofRows
private theorem box12112_23_gram903_right_eq : splitChild? row12112Orientation.signs box12112_23_gram903_run0 0 0 2 3 (58090224044426) true = box12112_23_gram903_right := by decide +kernel

private def box12112_23_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram903_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_23_gram904_run0 : Option (Grid 12) := box12112_23_gram904_run0Rows.map Grid.ofRows
private theorem box12112_23_gram904_run0_eq : (box12112_23_gram903_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_23_gram904_run0 := by decide +kernel

private theorem box12112_23_gram904_run : box12112_23_gram903_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_23_gram904_run0 :=
  box12112_23_gram904_run0_eq

private def box12112_23_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram904_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram904_left : Option (Grid 12) := box12112_23_gram904_leftRows.map Grid.ofRows
private theorem box12112_23_gram904_left_eq : splitChild? row12112Orientation.signs box12112_23_gram904_run0 0 0 3 6 (89859350602758) false = box12112_23_gram904_left := by decide +kernel

private def box12112_23_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram904_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram904_right : Option (Grid 12) := box12112_23_gram904_rightRows.map Grid.ofRows
private theorem box12112_23_gram904_right_eq : splitChild? row12112Orientation.signs box12112_23_gram904_run0 0 0 3 6 (89859350602758) true = box12112_23_gram904_right := by decide +kernel

private def box12112_23_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram904_left.bind (run row12112Orientation.signs 8 0x86528632653232868263865286326532))).map Grid.toRows)
private def box12112_23_gram905_run0 : Option (Grid 12) := box12112_23_gram905_run0Rows.map Grid.ofRows
private theorem box12112_23_gram905_run0_eq : (box12112_23_gram904_left.bind (run row12112Orientation.signs 8 0x86528632653232868263865286326532)) = box12112_23_gram905_run0 := by decide +kernel

private theorem box12112_23_gram905_run : box12112_23_gram904_left.bind (run row12112Orientation.signs 8 0x86528632653232868263865286326532) = box12112_23_gram905_run0 :=
  box12112_23_gram905_run0_eq

def box12112_23_gram905 : Tree 12 := .close 8 0x86528632653232868263865286326532
private theorem box12112_23_gram905_checked : box12112_23_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram904_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram905_run (by decide +kernel)

private def box12112_23_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram904_right.bind (run row12112Orientation.signs 11 0x32b77283b2637263b362728576837563b263b3626532))).map Grid.toRows)
private def box12112_23_gram906_run0 : Option (Grid 12) := box12112_23_gram906_run0Rows.map Grid.ofRows
private theorem box12112_23_gram906_run0_eq : (box12112_23_gram904_right.bind (run row12112Orientation.signs 11 0x32b77283b2637263b362728576837563b263b3626532)) = box12112_23_gram906_run0 := by decide +kernel

private theorem box12112_23_gram906_run : box12112_23_gram904_right.bind (run row12112Orientation.signs 11 0x32b77283b2637263b362728576837563b263b3626532) = box12112_23_gram906_run0 :=
  box12112_23_gram906_run0_eq

def box12112_23_gram906 : Tree 12 := .close 11 0x32b77283b2637263b362728576837563b263b3626532
private theorem box12112_23_gram906_checked : box12112_23_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram904_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram906_run (by decide +kernel)

def box12112_23_gram904 : Tree 12 := .split 1 0xb263 3 6 (89859350602758) box12112_23_gram905 box12112_23_gram906
private theorem box12112_23_gram904_checked : box12112_23_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram903_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram904_run box12112_23_gram904_left_eq box12112_23_gram904_right_eq box12112_23_gram905_checked box12112_23_gram906_checked

private theorem box12112_23_gram907_run : box12112_23_gram903_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram903_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram903_right

private def box12112_23_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram903_right 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram907_left : Option (Grid 12) := box12112_23_gram907_leftRows.map Grid.ofRows
private theorem box12112_23_gram907_left_eq : splitChild? row12112Orientation.signs box12112_23_gram903_right 0 0 3 6 (89859350602758) false = box12112_23_gram907_left := by decide +kernel

private def box12112_23_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram903_right 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram907_right : Option (Grid 12) := box12112_23_gram907_rightRows.map Grid.ofRows
private theorem box12112_23_gram907_right_eq : splitChild? row12112Orientation.signs box12112_23_gram903_right 0 0 3 6 (89859350602758) true = box12112_23_gram907_right := by decide +kernel

private def box12112_23_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram907_left.bind (run row12112Orientation.signs 5 0x75637683506365326032))).map Grid.toRows)
private def box12112_23_gram908_run0 : Option (Grid 12) := box12112_23_gram908_run0Rows.map Grid.ofRows
private theorem box12112_23_gram908_run0_eq : (box12112_23_gram907_left.bind (run row12112Orientation.signs 5 0x75637683506365326032)) = box12112_23_gram908_run0 := by decide +kernel

private theorem box12112_23_gram908_run : box12112_23_gram907_left.bind (run row12112Orientation.signs 5 0x75637683506365326032) = box12112_23_gram908_run0 :=
  box12112_23_gram908_run0_eq

private def box12112_23_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram908_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram908_left : Option (Grid 12) := box12112_23_gram908_leftRows.map Grid.ofRows
private theorem box12112_23_gram908_left_eq : splitChild? row12112Orientation.signs box12112_23_gram908_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram908_left := by decide +kernel

private def box12112_23_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram908_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram908_right : Option (Grid 12) := box12112_23_gram908_rightRows.map Grid.ofRows
private theorem box12112_23_gram908_right_eq : splitChild? row12112Orientation.signs box12112_23_gram908_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram908_right := by decide +kernel

private def box12112_23_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram908_left.bind (run row12112Orientation.signs 2 0x51207285))).map Grid.toRows)
private def box12112_23_gram909_run0 : Option (Grid 12) := box12112_23_gram909_run0Rows.map Grid.ofRows
private theorem box12112_23_gram909_run0_eq : (box12112_23_gram908_left.bind (run row12112Orientation.signs 2 0x51207285)) = box12112_23_gram909_run0 := by decide +kernel

private theorem box12112_23_gram909_run : box12112_23_gram908_left.bind (run row12112Orientation.signs 2 0x51207285) = box12112_23_gram909_run0 :=
  box12112_23_gram909_run0_eq

private def box12112_23_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram909_run0 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram909_left : Option (Grid 12) := box12112_23_gram909_leftRows.map Grid.ofRows
private theorem box12112_23_gram909_left_eq : splitChild? row12112Orientation.signs box12112_23_gram909_run0 0 0 2 3 (74114424315408) false = box12112_23_gram909_left := by decide +kernel

private def box12112_23_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram909_run0 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram909_right : Option (Grid 12) := box12112_23_gram909_rightRows.map Grid.ofRows
private theorem box12112_23_gram909_right_eq : splitChild? row12112Orientation.signs box12112_23_gram909_run0 0 0 2 3 (74114424315408) true = box12112_23_gram909_right := by decide +kernel

private def box12112_23_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram909_left.bind (run row12112Orientation.signs 32 0xb1949183b963b4a2b17293629162713242b142512130a2b85496b98695869386928632865186a8b5b863b5636382b372b1728632b132813286738173b263b3727632653271327283b2637263b162613251322130))).map Grid.toRows)
private def box12112_23_gram910_run0 : Option (Grid 12) := box12112_23_gram910_run0Rows.map Grid.ofRows
private theorem box12112_23_gram910_run0_eq : (box12112_23_gram909_left.bind (run row12112Orientation.signs 32 0xb1949183b963b4a2b17293629162713242b142512130a2b85496b98695869386928632865186a8b5b863b5636382b372b1728632b132813286738173b263b3727632653271327283b2637263b162613251322130)) = box12112_23_gram910_run0 := by decide +kernel

private def box12112_23_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram910_run0.bind (run row12112Orientation.signs 10 0xb1949183b963b4a2b17293629162713242b14251))).map Grid.toRows)
private def box12112_23_gram910_run32 : Option (Grid 12) := box12112_23_gram910_run32Rows.map Grid.ofRows
private theorem box12112_23_gram910_run32_eq : (box12112_23_gram910_run0.bind (run row12112Orientation.signs 10 0xb1949183b963b4a2b17293629162713242b14251)) = box12112_23_gram910_run32 := by decide +kernel

private theorem box12112_23_gram910_run : box12112_23_gram909_left.bind (run row12112Orientation.signs 42 0xb1949183b963b4a2b17293629162713242b142512130a2b85496b98695869386928632865186a8b5b863b5636382b372b1728632b132813286738173b263b3727632653271327283b2637263b162613251322130) = box12112_23_gram910_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1949183b963b4a2b17293629162713242b142512130a2b85496b98695869386928632865186a8b5b863b5636382b372b1728632b132813286738173b263b3727632653271327283b2637263b162613251322130 box12112_23_gram910_run0_eq (box12112_23_gram910_run32_eq)

def box12112_23_gram910 : Tree 12 := .close 42 0xb1949183b963b4a2b17293629162713242b142512130a2b85496b98695869386928632865186a8b5b863b5636382b372b1728632b132813286738173b263b3727632653271327283b2637263b162613251322130
private theorem box12112_23_gram910_checked : box12112_23_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram909_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram910_run (by decide +kernel)

private def box12112_23_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram909_right.bind (run row12112Orientation.signs 8 0x9271b1607263b0634253613251322130))).map Grid.toRows)
private def box12112_23_gram911_run0 : Option (Grid 12) := box12112_23_gram911_run0Rows.map Grid.ofRows
private theorem box12112_23_gram911_run0_eq : (box12112_23_gram909_right.bind (run row12112Orientation.signs 8 0x9271b1607263b0634253613251322130)) = box12112_23_gram911_run0 := by decide +kernel

private theorem box12112_23_gram911_run : box12112_23_gram909_right.bind (run row12112Orientation.signs 8 0x9271b1607263b0634253613251322130) = box12112_23_gram911_run0 :=
  box12112_23_gram911_run0_eq

private def box12112_23_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram911_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram911_left : Option (Grid 12) := box12112_23_gram911_leftRows.map Grid.ofRows
private theorem box12112_23_gram911_left_eq : splitChild? row12112Orientation.signs box12112_23_gram911_run0 0 0 3 6 (78023174260863) false = box12112_23_gram911_left := by decide +kernel

private def box12112_23_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram911_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram911_right : Option (Grid 12) := box12112_23_gram911_rightRows.map Grid.ofRows
private theorem box12112_23_gram911_right_eq : splitChild? row12112Orientation.signs box12112_23_gram911_run0 0 0 3 6 (78023174260863) true = box12112_23_gram911_right := by decide +kernel

private def box12112_23_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram911_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391b263b37293629271752172857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_23_gram912_run0 : Option (Grid 12) := box12112_23_gram912_run0Rows.map Grid.ofRows
private theorem box12112_23_gram912_run0_eq : (box12112_23_gram911_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391b263b37293629271752172857563b2637263a1947683916265326132)) = box12112_23_gram912_run0 := by decide +kernel

private theorem box12112_23_gram912_run : box12112_23_gram911_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b3724391b263b37293629271752172857563b2637263a1947683916265326132) = box12112_23_gram912_run0 :=
  box12112_23_gram912_run0_eq

private def box12112_23_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram912_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram912_left : Option (Grid 12) := box12112_23_gram912_leftRows.map Grid.ofRows
private theorem box12112_23_gram912_left_eq : splitChild? row12112Orientation.signs box12112_23_gram912_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram912_left := by decide +kernel

private def box12112_23_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram912_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram912_right : Option (Grid 12) := box12112_23_gram912_rightRows.map Grid.ofRows
private theorem box12112_23_gram912_right_eq : splitChild? row12112Orientation.signs box12112_23_gram912_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram912_right := by decide +kernel

private def box12112_23_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram912_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_23_gram913_run0 : Option (Grid 12) := box12112_23_gram913_run0Rows.map Grid.ofRows
private theorem box12112_23_gram913_run0_eq : (box12112_23_gram912_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285)) = box12112_23_gram913_run0 := by decide +kernel

private theorem box12112_23_gram913_run : box12112_23_gram912_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285) = box12112_23_gram913_run0 :=
  box12112_23_gram913_run0_eq

private def box12112_23_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram913_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram913_left : Option (Grid 12) := box12112_23_gram913_leftRows.map Grid.ofRows
private theorem box12112_23_gram913_left_eq : splitChild? row12112Orientation.signs box12112_23_gram913_run0 0 0 2 3 (82126524450899) false = box12112_23_gram913_left := by decide +kernel

private def box12112_23_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram913_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram913_right : Option (Grid 12) := box12112_23_gram913_rightRows.map Grid.ofRows
private theorem box12112_23_gram913_right_eq : splitChild? row12112Orientation.signs box12112_23_gram913_run0 0 0 2 3 (82126524450899) true = box12112_23_gram913_right := by decide +kernel

private def box12112_23_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram913_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3726532713251327283b2635382916261322130))).map Grid.toRows)
private def box12112_23_gram914_run0 : Option (Grid 12) := box12112_23_gram914_run0Rows.map Grid.ofRows
private theorem box12112_23_gram914_run0_eq : (box12112_23_gram913_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3726532713251327283b2635382916261322130)) = box12112_23_gram914_run0 := by decide +kernel

private theorem box12112_23_gram914_run : box12112_23_gram913_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b263b3726532713251327283b2635382916261322130) = box12112_23_gram914_run0 :=
  box12112_23_gram914_run0_eq

def box12112_23_gram914 : Tree 12 := .close 15 0x21b7b1a5a194b563b263b3726532713251327283b2635382916261322130
private theorem box12112_23_gram914_checked : box12112_23_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram913_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram914_run (by decide +kernel)

private def box12112_23_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram913_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b4324321643042107285b263b37240317521432142107283b2634253b37260322130))).map Grid.toRows)
private def box12112_23_gram915_run0 : Option (Grid 12) := box12112_23_gram915_run0Rows.map Grid.ofRows
private theorem box12112_23_gram915_run0_eq : (box12112_23_gram913_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b4324321643042107285b263b37240317521432142107283b2634253b37260322130)) = box12112_23_gram915_run0 := by decide +kernel

private theorem box12112_23_gram915_run : box12112_23_gram913_right.bind (run row12112Orientation.signs 22 0xb241b42142304296b172b4324321643042107285b263b37240317521432142107283b2634253b37260322130) = box12112_23_gram915_run0 :=
  box12112_23_gram915_run0_eq

def box12112_23_gram915 : Tree 12 := .close 22 0xb241b42142304296b172b4324321643042107285b263b37240317521432142107283b2634253b37260322130
private theorem box12112_23_gram915_checked : box12112_23_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram913_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram915_run (by decide +kernel)

def box12112_23_gram913 : Tree 12 := .split 7 0xb263b372b263b372b263b3727285 2 3 (82126524450899) box12112_23_gram914 box12112_23_gram915
private theorem box12112_23_gram913_checked : box12112_23_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram912_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram913_run box12112_23_gram913_left_eq box12112_23_gram913_right_eq box12112_23_gram914_checked box12112_23_gram915_checked

private def box12112_23_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram912_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b372b172a152b432a2b1439142515496958693865386b1a5b563b26365825182b372b1728632813271327283b263b37286528152653251327285428575837563b2635382b372))).map Grid.toRows)
private def box12112_23_gram916_run0 : Option (Grid 12) := box12112_23_gram916_run0Rows.map Grid.ofRows
private theorem box12112_23_gram916_run0_eq : (box12112_23_gram912_right.bind (run row12112Orientation.signs 32 0xb1a4b45343b2b372b172a152b432a2b1439142515496958693865386b1a5b563b26365825182b372b1728632813271327283b263b37286528152653251327285428575837563b2635382b372)) = box12112_23_gram916_run0 := by decide +kernel

private def box12112_23_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram916_run0.bind (run row12112Orientation.signs 6 0xb1a4b45343b2b372b172a152))).map Grid.toRows)
private def box12112_23_gram916_run32 : Option (Grid 12) := box12112_23_gram916_run32Rows.map Grid.ofRows
private theorem box12112_23_gram916_run32_eq : (box12112_23_gram916_run0.bind (run row12112Orientation.signs 6 0xb1a4b45343b2b372b172a152)) = box12112_23_gram916_run32 := by decide +kernel

private theorem box12112_23_gram916_run : box12112_23_gram912_right.bind (run row12112Orientation.signs 38 0xb1a4b45343b2b372b172a152b432a2b1439142515496958693865386b1a5b563b26365825182b372b1728632813271327283b263b37286528152653251327285428575837563b2635382b372) = box12112_23_gram916_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4b45343b2b372b172a152b432a2b1439142515496958693865386b1a5b563b26365825182b372b1728632813271327283b263b37286528152653251327285428575837563b2635382b372 box12112_23_gram916_run0_eq (box12112_23_gram916_run32_eq)

def box12112_23_gram916 : Tree 12 := .close 38 0xb1a4b45343b2b372b172a152b432a2b1439142515496958693865386b1a5b563b26365825182b372b1728632813271327283b263b37286528152653251327285428575837563b2635382b372
private theorem box12112_23_gram916_checked : box12112_23_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram912_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram916_run (by decide +kernel)

def box12112_23_gram912 : Tree 12 := .split 21 0xb263b372b263b372b263b3724391b263b37293629271752172857563b2637263a1947683916265326132 2 8 (-105745263104633) box12112_23_gram913 box12112_23_gram916
private theorem box12112_23_gram912_checked : box12112_23_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram911_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram912_run box12112_23_gram912_left_eq box12112_23_gram912_right_eq box12112_23_gram913_checked box12112_23_gram916_checked

private def box12112_23_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram911_right.bind (run row12112Orientation.signs 19 0xb263b372b863b263b3724210403143917285936292717521b263726372857683756391626132))).map Grid.toRows)
private def box12112_23_gram917_run0 : Option (Grid 12) := box12112_23_gram917_run0Rows.map Grid.ofRows
private theorem box12112_23_gram917_run0_eq : (box12112_23_gram911_right.bind (run row12112Orientation.signs 19 0xb263b372b863b263b3724210403143917285936292717521b263726372857683756391626132)) = box12112_23_gram917_run0 := by decide +kernel

private theorem box12112_23_gram917_run : box12112_23_gram911_right.bind (run row12112Orientation.signs 19 0xb263b372b863b263b3724210403143917285936292717521b263726372857683756391626132) = box12112_23_gram917_run0 :=
  box12112_23_gram917_run0_eq

private def box12112_23_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram917_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram917_left : Option (Grid 12) := box12112_23_gram917_leftRows.map Grid.ofRows
private theorem box12112_23_gram917_left_eq : splitChild? row12112Orientation.signs box12112_23_gram917_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram917_left := by decide +kernel

private def box12112_23_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram917_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram917_right : Option (Grid 12) := box12112_23_gram917_rightRows.map Grid.ofRows
private theorem box12112_23_gram917_right_eq : splitChild? row12112Orientation.signs box12112_23_gram917_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram917_right := by decide +kernel

private def box12112_23_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram917_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_23_gram918_run0 : Option (Grid 12) := box12112_23_gram918_run0Rows.map Grid.ofRows
private theorem box12112_23_gram918_run0_eq : (box12112_23_gram917_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727285)) = box12112_23_gram918_run0 := by decide +kernel

private theorem box12112_23_gram918_run : box12112_23_gram917_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727285) = box12112_23_gram918_run0 :=
  box12112_23_gram918_run0_eq

private def box12112_23_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram918_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram918_left : Option (Grid 12) := box12112_23_gram918_leftRows.map Grid.ofRows
private theorem box12112_23_gram918_left_eq : splitChild? row12112Orientation.signs box12112_23_gram918_run0 0 0 2 3 (82126524450899) false = box12112_23_gram918_left := by decide +kernel

private def box12112_23_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram918_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram918_right : Option (Grid 12) := box12112_23_gram918_rightRows.map Grid.ofRows
private theorem box12112_23_gram918_right_eq : splitChild? row12112Orientation.signs box12112_23_gram918_run0 0 0 2 3 (82126524450899) true = box12112_23_gram918_right := by decide +kernel

private def box12112_23_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram918_left.bind (run row12112Orientation.signs 28 0x615454b3b563b54343b2b372b3626532b432513264514351425154ba7283b563b263726342535382b372b3626532b4326132513243212130))).map Grid.toRows)
private def box12112_23_gram919_run0 : Option (Grid 12) := box12112_23_gram919_run0Rows.map Grid.ofRows
private theorem box12112_23_gram919_run0_eq : (box12112_23_gram918_left.bind (run row12112Orientation.signs 28 0x615454b3b563b54343b2b372b3626532b432513264514351425154ba7283b563b263726342535382b372b3626532b4326132513243212130)) = box12112_23_gram919_run0 := by decide +kernel

private theorem box12112_23_gram919_run : box12112_23_gram918_left.bind (run row12112Orientation.signs 28 0x615454b3b563b54343b2b372b3626532b432513264514351425154ba7283b563b263726342535382b372b3626532b4326132513243212130) = box12112_23_gram919_run0 :=
  box12112_23_gram919_run0_eq

def box12112_23_gram919 : Tree 12 := .close 28 0x615454b3b563b54343b2b372b3626532b432513264514351425154ba7283b563b263726342535382b372b3626532b4326132513243212130
private theorem box12112_23_gram919_checked : box12112_23_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram918_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram919_run (by decide +kernel)

private def box12112_23_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram918_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4326430423042106032403143212130))).map Grid.toRows)
private def box12112_23_gram920_run0 : Option (Grid 12) := box12112_23_gram920_run0Rows.map Grid.ofRows
private theorem box12112_23_gram920_run0_eq : (box12112_23_gram918_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4326430423042106032403143212130)) = box12112_23_gram920_run0 := by decide +kernel

private theorem box12112_23_gram920_run : box12112_23_gram918_right.bind (run row12112Orientation.signs 12 0xb241b4214296b172b4326430423042106032403143212130) = box12112_23_gram920_run0 :=
  box12112_23_gram920_run0_eq

def box12112_23_gram920 : Tree 12 := .close 12 0xb241b4214296b172b4326430423042106032403143212130
private theorem box12112_23_gram920_checked : box12112_23_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram918_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram920_run (by decide +kernel)

def box12112_23_gram918 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b372b263b372b263b3727285 2 3 (82126524450899) box12112_23_gram919 box12112_23_gram920
private theorem box12112_23_gram918_checked : box12112_23_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram917_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram918_run box12112_23_gram918_left_eq box12112_23_gram918_right_eq box12112_23_gram919_checked box12112_23_gram920_checked

private def box12112_23_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram917_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b453b54343b26382b372b43242b164514351421054ba8673b563b263b453b582b872b372b172763265327132513240314321549642857283b563b263958265825382b372))).map Grid.toRows)
private def box12112_23_gram921_run0 : Option (Grid 12) := box12112_23_gram921_run0Rows.map Grid.ofRows
private theorem box12112_23_gram921_run0_eq : (box12112_23_gram917_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b453b54343b26382b372b43242b164514351421054ba8673b563b263b453b582b872b372b172763265327132513240314321549642857283b563b263958265825382b372)) = box12112_23_gram921_run0 := by decide +kernel

private def box12112_23_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram921_run0.bind (run row12112Orientation.signs 5 0x42b3b2634263b453b543))).map Grid.toRows)
private def box12112_23_gram921_run32 : Option (Grid 12) := box12112_23_gram921_run32Rows.map Grid.ofRows
private theorem box12112_23_gram921_run32_eq : (box12112_23_gram921_run0.bind (run row12112Orientation.signs 5 0x42b3b2634263b453b543)) = box12112_23_gram921_run32 := by decide +kernel

private theorem box12112_23_gram921_run : box12112_23_gram917_right.bind (run row12112Orientation.signs 37 0x42b3b2634263b453b54343b26382b372b43242b164514351421054ba8673b563b263b453b582b872b372b172763265327132513240314321549642857283b563b263958265825382b372) = box12112_23_gram921_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x42b3b2634263b453b54343b26382b372b43242b164514351421054ba8673b563b263b453b582b872b372b172763265327132513240314321549642857283b563b263958265825382b372 box12112_23_gram921_run0_eq (box12112_23_gram921_run32_eq)

def box12112_23_gram921 : Tree 12 := .close 37 0x42b3b2634263b453b54343b26382b372b43242b164514351421054ba8673b563b263b453b582b872b372b172763265327132513240314321549642857283b563b263958265825382b372
private theorem box12112_23_gram921_checked : box12112_23_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram917_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram921_run (by decide +kernel)

def box12112_23_gram917 : Tree 12 := .split 19 0xb263b372b863b263b3724210403143917285936292717521b263726372857683756391626132 2 8 (-105745263104633) box12112_23_gram918 box12112_23_gram921
private theorem box12112_23_gram917_checked : box12112_23_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram911_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram917_run box12112_23_gram917_left_eq box12112_23_gram917_right_eq box12112_23_gram918_checked box12112_23_gram921_checked

def box12112_23_gram911 : Tree 12 := .split 8 0x9271b1607263b0634253613251322130 3 6 (78023174260863) box12112_23_gram912 box12112_23_gram917
private theorem box12112_23_gram911_checked : box12112_23_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram909_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram911_run box12112_23_gram911_left_eq box12112_23_gram911_right_eq box12112_23_gram912_checked box12112_23_gram917_checked

def box12112_23_gram909 : Tree 12 := .split 2 0x51207285 2 3 (74114424315408) box12112_23_gram910 box12112_23_gram911
private theorem box12112_23_gram909_checked : box12112_23_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram908_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram909_run box12112_23_gram909_left_eq box12112_23_gram909_right_eq box12112_23_gram910_checked box12112_23_gram911_checked

private def box12112_23_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram908_right.bind (run row12112Orientation.signs 10 0x9721723021309286328670837063806286528632))).map Grid.toRows)
private def box12112_23_gram922_run0 : Option (Grid 12) := box12112_23_gram922_run0Rows.map Grid.ofRows
private theorem box12112_23_gram922_run0_eq : (box12112_23_gram908_right.bind (run row12112Orientation.signs 10 0x9721723021309286328670837063806286528632)) = box12112_23_gram922_run0 := by decide +kernel

private theorem box12112_23_gram922_run : box12112_23_gram908_right.bind (run row12112Orientation.signs 10 0x9721723021309286328670837063806286528632) = box12112_23_gram922_run0 :=
  box12112_23_gram922_run0_eq

def box12112_23_gram922 : Tree 12 := .close 10 0x9721723021309286328670837063806286528632
private theorem box12112_23_gram922_checked : box12112_23_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram908_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram922_run (by decide +kernel)

def box12112_23_gram908 : Tree 12 := .split 5 0x75637683506365326032 2 8 (-94359057447180) box12112_23_gram909 box12112_23_gram922
private theorem box12112_23_gram908_checked : box12112_23_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram907_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram908_run box12112_23_gram908_left_eq box12112_23_gram908_right_eq box12112_23_gram909_checked box12112_23_gram922_checked

private def box12112_23_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram907_right.bind (run row12112Orientation.signs 6 0x726376836082865265326032))).map Grid.toRows)
private def box12112_23_gram923_run0 : Option (Grid 12) := box12112_23_gram923_run0Rows.map Grid.ofRows
private theorem box12112_23_gram923_run0_eq : (box12112_23_gram907_right.bind (run row12112Orientation.signs 6 0x726376836082865265326032)) = box12112_23_gram923_run0 := by decide +kernel

private theorem box12112_23_gram923_run : box12112_23_gram907_right.bind (run row12112Orientation.signs 6 0x726376836082865265326032) = box12112_23_gram923_run0 :=
  box12112_23_gram923_run0_eq

private def box12112_23_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram923_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram923_left : Option (Grid 12) := box12112_23_gram923_leftRows.map Grid.ofRows
private theorem box12112_23_gram923_left_eq : splitChild? row12112Orientation.signs box12112_23_gram923_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram923_left := by decide +kernel

private def box12112_23_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram923_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram923_right : Option (Grid 12) := box12112_23_gram923_rightRows.map Grid.ofRows
private theorem box12112_23_gram923_right_eq : splitChild? row12112Orientation.signs box12112_23_gram923_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram923_right := by decide +kernel

private def box12112_23_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram923_left.bind (run row12112Orientation.signs 2 0x51205063))).map Grid.toRows)
private def box12112_23_gram924_run0 : Option (Grid 12) := box12112_23_gram924_run0Rows.map Grid.ofRows
private theorem box12112_23_gram924_run0_eq : (box12112_23_gram923_left.bind (run row12112Orientation.signs 2 0x51205063)) = box12112_23_gram924_run0 := by decide +kernel

private theorem box12112_23_gram924_run : box12112_23_gram923_left.bind (run row12112Orientation.signs 2 0x51205063) = box12112_23_gram924_run0 :=
  box12112_23_gram924_run0_eq

private def box12112_23_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram924_run0 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram924_left : Option (Grid 12) := box12112_23_gram924_leftRows.map Grid.ofRows
private theorem box12112_23_gram924_left_eq : splitChild? row12112Orientation.signs box12112_23_gram924_run0 0 0 2 3 (74114424315408) false = box12112_23_gram924_left := by decide +kernel

private def box12112_23_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram924_run0 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram924_right : Option (Grid 12) := box12112_23_gram924_rightRows.map Grid.ofRows
private theorem box12112_23_gram924_right_eq : splitChild? row12112Orientation.signs box12112_23_gram924_run0 0 0 2 3 (74114424315408) true = box12112_23_gram924_right := by decide +kernel

private def box12112_23_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram924_left.bind (run row12112Orientation.signs 8 0x32102183816281528632613251322130))).map Grid.toRows)
private def box12112_23_gram925_run0 : Option (Grid 12) := box12112_23_gram925_run0Rows.map Grid.ofRows
private theorem box12112_23_gram925_run0_eq : (box12112_23_gram924_left.bind (run row12112Orientation.signs 8 0x32102183816281528632613251322130)) = box12112_23_gram925_run0 := by decide +kernel

private theorem box12112_23_gram925_run : box12112_23_gram924_left.bind (run row12112Orientation.signs 8 0x32102183816281528632613251322130) = box12112_23_gram925_run0 :=
  box12112_23_gram925_run0_eq

def box12112_23_gram925 : Tree 12 := .close 8 0x32102183816281528632613251322130
private theorem box12112_23_gram925_checked : box12112_23_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram924_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram925_run (by decide +kernel)

private def box12112_23_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram924_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b37243917285b362936292717521b12072857563b2637263b063425391626132513292712130))).map Grid.toRows)
private def box12112_23_gram926_run0 : Option (Grid 12) := box12112_23_gram926_run0Rows.map Grid.ofRows
private theorem box12112_23_gram926_run0_eq : (box12112_23_gram924_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b37243917285b362936292717521b12072857563b2637263b063425391626132513292712130)) = box12112_23_gram926_run0 := by decide +kernel

private def box12112_23_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram926_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_23_gram926_run32 : Option (Grid 12) := box12112_23_gram926_run32Rows.map Grid.ofRows
private theorem box12112_23_gram926_run32_eq : (box12112_23_gram926_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_23_gram926_run32 := by decide +kernel

private theorem box12112_23_gram926_run : box12112_23_gram924_right.bind (run row12112Orientation.signs 34 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b37243917285b362936292717521b12072857563b2637263b063425391626132513292712130) = box12112_23_gram926_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b37243917285b362936292717521b12072857563b2637263b063425391626132513292712130 box12112_23_gram926_run0_eq (box12112_23_gram926_run32_eq)

private def box12112_23_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram926_run32 0 0 3 6 (101695526944653) false).map Grid.toRows)
private def box12112_23_gram926_left : Option (Grid 12) := box12112_23_gram926_leftRows.map Grid.ofRows
private theorem box12112_23_gram926_left_eq : splitChild? row12112Orientation.signs box12112_23_gram926_run32 0 0 3 6 (101695526944653) false = box12112_23_gram926_left := by decide +kernel

private def box12112_23_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram926_run32 0 0 3 6 (101695526944653) true).map Grid.toRows)
private def box12112_23_gram926_right : Option (Grid 12) := box12112_23_gram926_rightRows.map Grid.ofRows
private theorem box12112_23_gram926_right_eq : splitChild? row12112Orientation.signs box12112_23_gram926_run32 0 0 3 6 (101695526944653) true = box12112_23_gram926_right := by decide +kernel

private def box12112_23_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram926_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba4296b563b263b372b362b4324031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032))).map Grid.toRows)
private def box12112_23_gram927_run0 : Option (Grid 12) := box12112_23_gram927_run0Rows.map Grid.ofRows
private theorem box12112_23_gram927_run0_eq : (box12112_23_gram926_left.bind (run row12112Orientation.signs 32 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba4296b563b263b372b362b4324031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032)) = box12112_23_gram927_run0 := by decide +kernel

private def box12112_23_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram927_run0.bind (run row12112Orientation.signs 26 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba))).map Grid.toRows)
private def box12112_23_gram927_run32 : Option (Grid 12) := box12112_23_gram927_run32Rows.map Grid.ofRows
private theorem box12112_23_gram927_run32_eq : (box12112_23_gram927_run0.bind (run row12112Orientation.signs 26 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba)) = box12112_23_gram927_run32 := by decide +kernel

private theorem box12112_23_gram927_run : box12112_23_gram926_left.bind (run row12112Orientation.signs 58 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba4296b563b263b372b362b4324031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032) = box12112_23_gram927_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba4296b563b263b372b362b4324031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032 box12112_23_gram927_run0_eq (box12112_23_gram927_run32_eq)

def box12112_23_gram927 : Tree 12 := .close 58 0x61949174645374b2b4324251b241b42174214321423054ba42967483b563b2638453b372b172b4326451403143214230421054ba4296b563b263b372b362b4324031432164304210b263b372b3624031432172857563b2637263b372b36243917683b2637263b372b36293629162653261326032
private theorem box12112_23_gram927_checked : box12112_23_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram927_run (by decide +kernel)

private def box12112_23_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram926_right.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b372b362b43243214210b263b37243914031b2637263b372b362936243919271728576837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_23_gram928_run0 : Option (Grid 12) := box12112_23_gram928_run0Rows.map Grid.ofRows
private theorem box12112_23_gram928_run0_eq : (box12112_23_gram926_right.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b372b362b43243214210b263b37243914031b2637263b372b362936243919271728576837563b2637263b372b3629362916265326132)) = box12112_23_gram928_run0 := by decide +kernel

private def box12112_23_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram928_run0.bind (run row12112Orientation.signs 8 0xb172b14242b1b241b4214296b172b132))).map Grid.toRows)
private def box12112_23_gram928_run32 : Option (Grid 12) := box12112_23_gram928_run32Rows.map Grid.ofRows
private theorem box12112_23_gram928_run32_eq : (box12112_23_gram928_run0.bind (run row12112Orientation.signs 8 0xb172b14242b1b241b4214296b172b132)) = box12112_23_gram928_run32 := by decide +kernel

private theorem box12112_23_gram928_run : box12112_23_gram926_right.bind (run row12112Orientation.signs 40 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b372b362b43243214210b263b37243914031b2637263b372b362936243919271728576837563b2637263b372b3629362916265326132) = box12112_23_gram928_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b372b362b43243214210b263b37243914031b2637263b372b362936243919271728576837563b2637263b372b3629362916265326132 box12112_23_gram928_run0_eq (box12112_23_gram928_run32_eq)

def box12112_23_gram928 : Tree 12 := .close 40 0xb172b14242b1b241b4214296b172b1326451425154bab563b263b372b362b43243214210b263b37243914031b2637263b372b362936243919271728576837563b2637263b372b3629362916265326132
private theorem box12112_23_gram928_checked : box12112_23_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram928_run (by decide +kernel)

def box12112_23_gram926 : Tree 12 := .split 34 0xb263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b37243917285b362936292717521b12072857563b2637263b063425391626132513292712130 3 6 (101695526944653) box12112_23_gram927 box12112_23_gram928
private theorem box12112_23_gram926_checked : box12112_23_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram924_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram926_run box12112_23_gram926_left_eq box12112_23_gram926_right_eq box12112_23_gram927_checked box12112_23_gram928_checked

def box12112_23_gram924 : Tree 12 := .split 2 0x51205063 2 3 (74114424315408) box12112_23_gram925 box12112_23_gram926
private theorem box12112_23_gram924_checked : box12112_23_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram923_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram924_run box12112_23_gram924_left_eq box12112_23_gram924_right_eq box12112_23_gram925_checked box12112_23_gram926_checked

private def box12112_23_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram923_right.bind (run row12112Orientation.signs 7 0x8032328032606082806286328620))).map Grid.toRows)
private def box12112_23_gram929_run0 : Option (Grid 12) := box12112_23_gram929_run0Rows.map Grid.ofRows
private theorem box12112_23_gram929_run0_eq : (box12112_23_gram923_right.bind (run row12112Orientation.signs 7 0x8032328032606082806286328620)) = box12112_23_gram929_run0 := by decide +kernel

private theorem box12112_23_gram929_run : box12112_23_gram923_right.bind (run row12112Orientation.signs 7 0x8032328032606082806286328620) = box12112_23_gram929_run0 :=
  box12112_23_gram929_run0_eq

def box12112_23_gram929 : Tree 12 := .close 7 0x8032328032606082806286328620
private theorem box12112_23_gram929_checked : box12112_23_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram923_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram929_run (by decide +kernel)

def box12112_23_gram923 : Tree 12 := .split 6 0x726376836082865265326032 2 8 (-94359057447180) box12112_23_gram924 box12112_23_gram929
private theorem box12112_23_gram923_checked : box12112_23_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram907_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram923_run box12112_23_gram923_left_eq box12112_23_gram923_right_eq box12112_23_gram924_checked box12112_23_gram929_checked

def box12112_23_gram907 : Tree 12 := .split 0 0x0 3 6 (89859350602758) box12112_23_gram908 box12112_23_gram923
private theorem box12112_23_gram907_checked : box12112_23_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram903_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram907_run box12112_23_gram907_left_eq box12112_23_gram907_right_eq box12112_23_gram908_checked box12112_23_gram923_checked

def box12112_23_gram903 : Tree 12 := .split 1 0x6582 2 3 (58090224044426) box12112_23_gram904 box12112_23_gram907
private theorem box12112_23_gram903_checked : box12112_23_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram902_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram903_run box12112_23_gram903_left_eq box12112_23_gram903_right_eq box12112_23_gram904_checked box12112_23_gram907_checked

private theorem box12112_23_gram930_run : box12112_23_gram902_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram902_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram902_right

private def box12112_23_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram902_right 0 0 2 3 (58090224044426) false).map Grid.toRows)
private def box12112_23_gram930_left : Option (Grid 12) := box12112_23_gram930_leftRows.map Grid.ofRows
private theorem box12112_23_gram930_left_eq : splitChild? row12112Orientation.signs box12112_23_gram902_right 0 0 2 3 (58090224044426) false = box12112_23_gram930_left := by decide +kernel

private def box12112_23_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram902_right 0 0 2 3 (58090224044426) true).map Grid.toRows)
private def box12112_23_gram930_right : Option (Grid 12) := box12112_23_gram930_rightRows.map Grid.ofRows
private theorem box12112_23_gram930_right_eq : splitChild? row12112Orientation.signs box12112_23_gram902_right 0 0 2 3 (58090224044426) true = box12112_23_gram930_right := by decide +kernel

private def box12112_23_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram930_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032))).map Grid.toRows)
private def box12112_23_gram931_run0 : Option (Grid 12) := box12112_23_gram931_run0Rows.map Grid.ofRows
private theorem box12112_23_gram931_run0_eq : (box12112_23_gram930_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032)) = box12112_23_gram931_run0 := by decide +kernel

private theorem box12112_23_gram931_run : box12112_23_gram930_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032) = box12112_23_gram931_run0 :=
  box12112_23_gram931_run0_eq

def box12112_23_gram931 : Tree 12 := .close 8 0x60526532658250628620658260826032
private theorem box12112_23_gram931_checked : box12112_23_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram930_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram931_run (by decide +kernel)

private def box12112_23_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram930_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_23_gram932_run0 : Option (Grid 12) := box12112_23_gram932_run0Rows.map Grid.ofRows
private theorem box12112_23_gram932_run0_eq : (box12112_23_gram930_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_23_gram932_run0 := by decide +kernel

private theorem box12112_23_gram932_run : box12112_23_gram930_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_23_gram932_run0 :=
  box12112_23_gram932_run0_eq

def box12112_23_gram932 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_23_gram932_checked : box12112_23_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram930_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram932_run (by decide +kernel)

def box12112_23_gram930 : Tree 12 := .split 0 0x0 2 3 (58090224044426) box12112_23_gram931 box12112_23_gram932
private theorem box12112_23_gram930_checked : box12112_23_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram902_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram930_run box12112_23_gram930_left_eq box12112_23_gram930_right_eq box12112_23_gram931_checked box12112_23_gram932_checked

def box12112_23_gram902 : Tree 12 := .split 2 0x61308673 2 8 (-71586646132274) box12112_23_gram903 box12112_23_gram930
theorem box12112_23_gram902_checked : box12112_23_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram840_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram902_run box12112_23_gram902_left_eq box12112_23_gram902_right_eq box12112_23_gram903_checked box12112_23_gram930_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

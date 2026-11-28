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
private theorem box5498_10_gram55_run : box5498_10_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram1_right

private def box5498_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram1_right 0 0 2 8 (-161990188302143) false).map Grid.toRows)
private def box5498_10_gram55_left : Option (Grid 12) := box5498_10_gram55_leftRows.map Grid.ofRows
private theorem box5498_10_gram55_left_eq : splitChild? row5498Orientation.signs box5498_10_gram1_right 0 0 2 8 (-161990188302143) false = box5498_10_gram55_left := by decide +kernel

private def box5498_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram1_right 0 0 2 8 (-161990188302143) true).map Grid.toRows)
private def box5498_10_gram55_right : Option (Grid 12) := box5498_10_gram55_rightRows.map Grid.ofRows
private theorem box5498_10_gram55_right_eq : splitChild? row5498Orientation.signs box5498_10_gram1_right 0 0 2 8 (-161990188302143) true = box5498_10_gram55_right := by decide +kernel

private def box5498_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram55_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_10_gram56_run0 : Option (Grid 12) := box5498_10_gram56_run0Rows.map Grid.ofRows
private theorem box5498_10_gram56_run0_eq : (box5498_10_gram55_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_10_gram56_run0 := by decide +kernel

private theorem box5498_10_gram56_run : box5498_10_gram55_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_10_gram56_run0 :=
  box5498_10_gram56_run0_eq

private def box5498_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram56_run0 0 0 3 8 (160244914980893) false).map Grid.toRows)
private def box5498_10_gram56_left : Option (Grid 12) := box5498_10_gram56_leftRows.map Grid.ofRows
private theorem box5498_10_gram56_left_eq : splitChild? row5498Orientation.signs box5498_10_gram56_run0 0 0 3 8 (160244914980893) false = box5498_10_gram56_left := by decide +kernel

private def box5498_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram56_run0 0 0 3 8 (160244914980893) true).map Grid.toRows)
private def box5498_10_gram56_right : Option (Grid 12) := box5498_10_gram56_rightRows.map Grid.ofRows
private theorem box5498_10_gram56_right_eq : splitChild? row5498Orientation.signs box5498_10_gram56_run0 0 0 3 8 (160244914980893) true = box5498_10_gram56_right := by decide +kernel

private theorem box5498_10_gram57_run : box5498_10_gram56_left.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram56_left :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram56_left

private def box5498_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram56_left 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram57_left : Option (Grid 12) := box5498_10_gram57_leftRows.map Grid.ofRows
private theorem box5498_10_gram57_left_eq : splitChild? row5498Orientation.signs box5498_10_gram56_left 0 0 2 3 (84284520455914) false = box5498_10_gram57_left := by decide +kernel

private def box5498_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram56_left 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram57_right : Option (Grid 12) := box5498_10_gram57_rightRows.map Grid.ofRows
private theorem box5498_10_gram57_right_eq : splitChild? row5498Orientation.signs box5498_10_gram56_left 0 0 2 3 (84284520455914) true = box5498_10_gram57_right := by decide +kernel

private def box5498_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram57_left.bind (run row5498Orientation.signs 8 0x21303261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_10_gram58_run0 : Option (Grid 12) := box5498_10_gram58_run0Rows.map Grid.ofRows
private theorem box5498_10_gram58_run0_eq : (box5498_10_gram57_left.bind (run row5498Orientation.signs 8 0x21303261613021306032326161302130603232612130)) = box5498_10_gram58_run0 := by decide +kernel

private def box5498_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram58_run0.bind (run row5498Orientation.signs 3 0x213032616130))).map Grid.toRows)
private def box5498_10_gram58_run8 : Option (Grid 12) := box5498_10_gram58_run8Rows.map Grid.ofRows
private theorem box5498_10_gram58_run8_eq : (box5498_10_gram58_run0.bind (run row5498Orientation.signs 3 0x213032616130)) = box5498_10_gram58_run8 := by decide +kernel

private theorem box5498_10_gram58_run : box5498_10_gram57_left.bind (run row5498Orientation.signs 11 0x21303261613021306032326161302130603232612130) = box5498_10_gram58_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x21303261613021306032326161302130603232612130 box5498_10_gram58_run0_eq (box5498_10_gram58_run8_eq)

private def box5498_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram58_run8 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram58_left : Option (Grid 12) := box5498_10_gram58_leftRows.map Grid.ofRows
private theorem box5498_10_gram58_left_eq : splitChild? row5498Orientation.signs box5498_10_gram58_run8 0 0 2 8 (-184920933208459) false = box5498_10_gram58_left := by decide +kernel

private def box5498_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram58_run8 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram58_right : Option (Grid 12) := box5498_10_gram58_rightRows.map Grid.ofRows
private theorem box5498_10_gram58_right_eq : splitChild? row5498Orientation.signs box5498_10_gram58_run8 0 0 2 8 (-184920933208459) true = box5498_10_gram58_right := by decide +kernel

private def box5498_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram58_left.bind (run row5498Orientation.signs 8 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_10_gram59_run0 : Option (Grid 12) := box5498_10_gram59_run0Rows.map Grid.ofRows
private theorem box5498_10_gram59_run0_eq : (box5498_10_gram58_left.bind (run row5498Orientation.signs 8 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0b5825362b0625062b283658286528632)) = box5498_10_gram59_run0 := by decide +kernel

private def box5498_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram59_run0.bind (run row5498Orientation.signs 8 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0))).map Grid.toRows)
private def box5498_10_gram59_run8 : Option (Grid 12) := box5498_10_gram59_run8Rows.map Grid.ofRows
private theorem box5498_10_gram59_run8_eq : (box5498_10_gram59_run0.bind (run row5498Orientation.signs 8 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0)) = box5498_10_gram59_run8 := by decide +kernel

private def box5498_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram59_run8.bind (run row5498Orientation.signs 7 0x5421512042b8b495b5832163b253))).map Grid.toRows)
private def box5498_10_gram59_run16 : Option (Grid 12) := box5498_10_gram59_run16Rows.map Grid.ofRows
private theorem box5498_10_gram59_run16_eq : (box5498_10_gram59_run8.bind (run row5498Orientation.signs 7 0x5421512042b8b495b5832163b253)) = box5498_10_gram59_run16 := by decide +kernel

private theorem box5498_10_gram59_run : box5498_10_gram58_left.bind (run row5498Orientation.signs 23 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0b5825362b0625062b283658286528632) = box5498_10_gram59_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0b5825362b0625062b283658286528632 box5498_10_gram59_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0 box5498_10_gram59_run8_eq (box5498_10_gram59_run16_eq))

def box5498_10_gram59 : Tree 12 := .close 23 0x5421512042b8b495b5832163b2536152513253205120b3855063538775b0b5825362b0625062b283658286528632
private theorem box5498_10_gram59_checked : box5498_10_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram59_run (by decide +kernel)

private theorem box5498_10_gram60_run : box5498_10_gram58_right.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram58_right :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram58_right

private def box5498_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram58_right 0 0 3 8 (137605048961452) false).map Grid.toRows)
private def box5498_10_gram60_left : Option (Grid 12) := box5498_10_gram60_leftRows.map Grid.ofRows
private theorem box5498_10_gram60_left_eq : splitChild? row5498Orientation.signs box5498_10_gram58_right 0 0 3 8 (137605048961452) false = box5498_10_gram60_left := by decide +kernel

private def box5498_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram58_right 0 0 3 8 (137605048961452) true).map Grid.toRows)
private def box5498_10_gram60_right : Option (Grid 12) := box5498_10_gram60_rightRows.map Grid.ofRows
private theorem box5498_10_gram60_right_eq : splitChild? row5498Orientation.signs box5498_10_gram58_right 0 0 3 8 (137605048961452) true = box5498_10_gram60_right := by decide +kernel

private theorem box5498_10_gram61_run : box5498_10_gram60_left.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram60_left :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram60_left

private def box5498_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram60_left 0 0 2 3 (68870579886036) false).map Grid.toRows)
private def box5498_10_gram61_left : Option (Grid 12) := box5498_10_gram61_leftRows.map Grid.ofRows
private theorem box5498_10_gram61_left_eq : splitChild? row5498Orientation.signs box5498_10_gram60_left 0 0 2 3 (68870579886036) false = box5498_10_gram61_left := by decide +kernel

private def box5498_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram60_left 0 0 2 3 (68870579886036) true).map Grid.toRows)
private def box5498_10_gram61_right : Option (Grid 12) := box5498_10_gram61_rightRows.map Grid.ofRows
private theorem box5498_10_gram61_right_eq : splitChild? row5498Orientation.signs box5498_10_gram60_left 0 0 2 3 (68870579886036) true = box5498_10_gram61_right := by decide +kernel

private def box5498_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram61_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_10_gram62_run0 : Option (Grid 12) := box5498_10_gram62_run0Rows.map Grid.ofRows
private theorem box5498_10_gram62_run0_eq : (box5498_10_gram61_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_10_gram62_run0 := by decide +kernel

private theorem box5498_10_gram62_run : box5498_10_gram61_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_10_gram62_run0 :=
  box5498_10_gram62_run0_eq

def box5498_10_gram62 : Tree 12 := .close 2 0x32102163
private theorem box5498_10_gram62_checked : box5498_10_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram62_run (by decide +kernel)

private def box5498_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram61_right.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130))).map Grid.toRows)
private def box5498_10_gram63_run0 : Option (Grid 12) := box5498_10_gram63_run0Rows.map Grid.ofRows
private theorem box5498_10_gram63_run0_eq : (box5498_10_gram61_right.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130)) = box5498_10_gram63_run0 := by decide +kernel

private def box5498_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram63_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b8))).map Grid.toRows)
private def box5498_10_gram63_run8 : Option (Grid 12) := box5498_10_gram63_run8Rows.map Grid.ofRows
private theorem box5498_10_gram63_run8_eq : (box5498_10_gram63_run0.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b8)) = box5498_10_gram63_run8 := by decide +kernel

private def box5498_10_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram63_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283))).map Grid.toRows)
private def box5498_10_gram63_run16 : Option (Grid 12) := box5498_10_gram63_run16Rows.map Grid.ofRows
private theorem box5498_10_gram63_run16_eq : (box5498_10_gram63_run8.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283)) = box5498_10_gram63_run16 := by decide +kernel

private def box5498_10_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram63_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b4536453425375435382))).map Grid.toRows)
private def box5498_10_gram63_run24 : Option (Grid 12) := box5498_10_gram63_run24Rows.map Grid.ofRows
private theorem box5498_10_gram63_run24_eq : (box5498_10_gram63_run16.bind (run row5498Orientation.signs 8 0x42b77285b465b574b27475837483b4536453425375435382)) = box5498_10_gram63_run24 := by decide +kernel

private def box5498_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram63_run24.bind (run row5498Orientation.signs 4 0x42b77285b465b574))).map Grid.toRows)
private def box5498_10_gram63_run32 : Option (Grid 12) := box5498_10_gram63_run32Rows.map Grid.ofRows
private theorem box5498_10_gram63_run32_eq : (box5498_10_gram63_run24.bind (run row5498Orientation.signs 4 0x42b77285b465b574)) = box5498_10_gram63_run32 := by decide +kernel

private theorem box5498_10_gram63_run : box5498_10_gram61_right.bind (run row5498Orientation.signs 36 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130) = box5498_10_gram63_run32 :=
  run_from_eq row5498Orientation.signs 8 28 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130 box5498_10_gram63_run0_eq (run_from_eq row5498Orientation.signs 8 20 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b8 box5498_10_gram63_run8_eq (run_from_eq row5498Orientation.signs 8 12 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283 box5498_10_gram63_run16_eq (run_from_eq row5498Orientation.signs 8 4 0x42b77285b465b574b27475837483b4536453425375435382 box5498_10_gram63_run24_eq (box5498_10_gram63_run32_eq))))

def box5498_10_gram63 : Tree 12 := .close 36 0x42b77285b465b574b27475837483b453645342537543538253626532643143215387728574834283438175b0b5825362b0625062813264b842b8b283658281628632603272312130
private theorem box5498_10_gram63_checked : box5498_10_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram63_run (by decide +kernel)

def box5498_10_gram61 : Tree 12 := .split 0 0x0 2 3 (68870579886036) box5498_10_gram62 box5498_10_gram63
private theorem box5498_10_gram61_checked : box5498_10_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram61_run box5498_10_gram61_left_eq box5498_10_gram61_right_eq box5498_10_gram62_checked box5498_10_gram63_checked

private def box5498_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram60_right.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b062506243814031b3874387b2837183817365828632))).map Grid.toRows)
private def box5498_10_gram64_run0 : Option (Grid 12) := box5498_10_gram64_run0Rows.map Grid.ofRows
private theorem box5498_10_gram64_run0_eq : (box5498_10_gram60_right.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b062506243814031b3874387b2837183817365828632)) = box5498_10_gram64_run0 := by decide +kernel

private def box5498_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram64_run0.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b06250624381))).map Grid.toRows)
private def box5498_10_gram64_run8 : Option (Grid 12) := box5498_10_gram64_run8Rows.map Grid.ofRows
private theorem box5498_10_gram64_run8_eq : (box5498_10_gram64_run0.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b06250624381)) = box5498_10_gram64_run8 := by decide +kernel

private def box5498_10_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram64_run8.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0))).map Grid.toRows)
private def box5498_10_gram64_run16 : Option (Grid 12) := box5498_10_gram64_run16Rows.map Grid.ofRows
private theorem box5498_10_gram64_run16_eq : (box5498_10_gram64_run8.bind (run row5498Orientation.signs 8 0xb1747483b173b172713272314321b470431042b8728571634071403175b0)) = box5498_10_gram64_run16 := by decide +kernel

private def box5498_10_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram64_run16.bind (run row5498Orientation.signs 7 0xb1747483b173b172713272314321))).map Grid.toRows)
private def box5498_10_gram64_run24 : Option (Grid 12) := box5498_10_gram64_run24Rows.map Grid.ofRows
private theorem box5498_10_gram64_run24_eq : (box5498_10_gram64_run16.bind (run row5498Orientation.signs 7 0xb1747483b173b172713272314321)) = box5498_10_gram64_run24 := by decide +kernel

private theorem box5498_10_gram64_run : box5498_10_gram60_right.bind (run row5498Orientation.signs 31 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b062506243814031b3874387b2837183817365828632) = box5498_10_gram64_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b062506243814031b3874387b2837183817365828632 box5498_10_gram64_run0_eq (run_from_eq row5498Orientation.signs 8 15 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b06250624381 box5498_10_gram64_run8_eq (run_from_eq row5498Orientation.signs 8 7 0xb1747483b173b172713272314321b470431042b8728571634071403175b0 box5498_10_gram64_run16_eq (box5498_10_gram64_run24_eq)))

def box5498_10_gram64 : Tree 12 := .close 31 0xb1747483b173b172713272314321b470431042b8728571634071403175b0b47076b37483b582b162b062506243814031b3874387b2837183817365828632
private theorem box5498_10_gram64_checked : box5498_10_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram64_run (by decide +kernel)

def box5498_10_gram60 : Tree 12 := .split 0 0x0 3 8 (137605048961452) box5498_10_gram61 box5498_10_gram64
private theorem box5498_10_gram60_checked : box5498_10_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram60_run box5498_10_gram60_left_eq box5498_10_gram60_right_eq box5498_10_gram61_checked box5498_10_gram64_checked

def box5498_10_gram58 : Tree 12 := .split 11 0x21303261613021306032326161302130603232612130 2 8 (-184920933208459) box5498_10_gram59 box5498_10_gram60
private theorem box5498_10_gram58_checked : box5498_10_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram58_run box5498_10_gram58_left_eq box5498_10_gram58_right_eq box5498_10_gram59_checked box5498_10_gram60_checked

private def box5498_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram57_right.bind (run row5498Orientation.signs 8 0x32107163b062506260322130321076b36582b36221303210b28386322130))).map Grid.toRows)
private def box5498_10_gram65_run0 : Option (Grid 12) := box5498_10_gram65_run0Rows.map Grid.ofRows
private theorem box5498_10_gram65_run0_eq : (box5498_10_gram57_right.bind (run row5498Orientation.signs 8 0x32107163b062506260322130321076b36582b36221303210b28386322130)) = box5498_10_gram65_run0 := by decide +kernel

private def box5498_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram65_run0.bind (run row5498Orientation.signs 7 0x32107163b0625062603221303210))).map Grid.toRows)
private def box5498_10_gram65_run8 : Option (Grid 12) := box5498_10_gram65_run8Rows.map Grid.ofRows
private theorem box5498_10_gram65_run8_eq : (box5498_10_gram65_run0.bind (run row5498Orientation.signs 7 0x32107163b0625062603221303210)) = box5498_10_gram65_run8 := by decide +kernel

private theorem box5498_10_gram65_run : box5498_10_gram57_right.bind (run row5498Orientation.signs 15 0x32107163b062506260322130321076b36582b36221303210b28386322130) = box5498_10_gram65_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x32107163b062506260322130321076b36582b36221303210b28386322130 box5498_10_gram65_run0_eq (box5498_10_gram65_run8_eq)

private def box5498_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram65_run8 0 0 2 8 (-184920933208459) false).map Grid.toRows)
private def box5498_10_gram65_left : Option (Grid 12) := box5498_10_gram65_leftRows.map Grid.ofRows
private theorem box5498_10_gram65_left_eq : splitChild? row5498Orientation.signs box5498_10_gram65_run8 0 0 2 8 (-184920933208459) false = box5498_10_gram65_left := by decide +kernel

private def box5498_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram65_run8 0 0 2 8 (-184920933208459) true).map Grid.toRows)
private def box5498_10_gram65_right : Option (Grid 12) := box5498_10_gram65_rightRows.map Grid.ofRows
private theorem box5498_10_gram65_right_eq : splitChild? row5498Orientation.signs box5498_10_gram65_run8 0 0 2 8 (-184920933208459) true = box5498_10_gram65_right := by decide +kernel

private def box5498_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram65_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b5325387b582b36275b0b283b582))).map Grid.toRows)
private def box5498_10_gram66_run0 : Option (Grid 12) := box5498_10_gram66_run0Rows.map Grid.ofRows
private theorem box5498_10_gram66_run0_eq : (box5498_10_gram65_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b485b5325387b582b36275b0b283b582)) = box5498_10_gram66_run0 := by decide +kernel

private def box5498_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram66_run0.bind (run row5498Orientation.signs 4 0x324142b8438774b5))).map Grid.toRows)
private def box5498_10_gram66_run8 : Option (Grid 12) := box5498_10_gram66_run8Rows.map Grid.ofRows
private theorem box5498_10_gram66_run8_eq : (box5498_10_gram66_run0.bind (run row5498Orientation.signs 4 0x324142b8438774b5)) = box5498_10_gram66_run8 := by decide +kernel

private theorem box5498_10_gram66_run : box5498_10_gram65_left.bind (run row5498Orientation.signs 12 0x324142b8438774b5b485b5325387b582b36275b0b283b582) = box5498_10_gram66_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x324142b8438774b5b485b5325387b582b36275b0b283b582 box5498_10_gram66_run0_eq (box5498_10_gram66_run8_eq)

def box5498_10_gram66 : Tree 12 := .close 12 0x324142b8438774b5b485b5325387b582b36275b0b283b582
private theorem box5498_10_gram66_checked : box5498_10_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram66_run (by decide +kernel)

private def box5498_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632))).map Grid.toRows)
private def box5498_10_gram67_run0 : Option (Grid 12) := box5498_10_gram67_run0Rows.map Grid.ofRows
private theorem box5498_10_gram67_run0_eq : (box5498_10_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632)) = box5498_10_gram67_run0 := by decide +kernel

private theorem box5498_10_gram67_run : box5498_10_gram65_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632) = box5498_10_gram67_run0 :=
  box5498_10_gram67_run0_eq

private def box5498_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram67_run0 0 0 3 8 (137605048961452) false).map Grid.toRows)
private def box5498_10_gram67_left : Option (Grid 12) := box5498_10_gram67_leftRows.map Grid.ofRows
private theorem box5498_10_gram67_left_eq : splitChild? row5498Orientation.signs box5498_10_gram67_run0 0 0 3 8 (137605048961452) false = box5498_10_gram67_left := by decide +kernel

private def box5498_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram67_run0 0 0 3 8 (137605048961452) true).map Grid.toRows)
private def box5498_10_gram67_right : Option (Grid 12) := box5498_10_gram67_rightRows.map Grid.ofRows
private theorem box5498_10_gram67_right_eq : splitChild? row5498Orientation.signs box5498_10_gram67_run0 0 0 3 8 (137605048961452) true = box5498_10_gram67_right := by decide +kernel

private def box5498_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram67_left.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b453425381525142435142517285b3655142653242515320512042b8b495b583506365325387))).map Grid.toRows)
private def box5498_10_gram68_run0 : Option (Grid 12) := box5498_10_gram68_run0Rows.map Grid.ofRows
private theorem box5498_10_gram68_run0_eq : (box5498_10_gram67_left.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b453425381525142435142517285b3655142653242515320512042b8b495b583506365325387)) = box5498_10_gram68_run0 := by decide +kernel

private def box5498_10_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram68_run0.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b453425381525142435142517285b365514265324251))).map Grid.toRows)
private def box5498_10_gram68_run8 : Option (Grid 12) := box5498_10_gram68_run8Rows.map Grid.ofRows
private theorem box5498_10_gram68_run8_eq : (box5498_10_gram68_run0.bind (run row5498Orientation.signs 8 0x21b6b184b2747483b453425381525142435142517285b365514265324251)) = box5498_10_gram68_run8 := by decide +kernel

private def box5498_10_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram68_run8.bind (run row5498Orientation.signs 7 0x21b6b184b2747483b45342538152))).map Grid.toRows)
private def box5498_10_gram68_run16 : Option (Grid 12) := box5498_10_gram68_run16Rows.map Grid.ofRows
private theorem box5498_10_gram68_run16_eq : (box5498_10_gram68_run8.bind (run row5498Orientation.signs 7 0x21b6b184b2747483b45342538152)) = box5498_10_gram68_run16 := by decide +kernel

private theorem box5498_10_gram68_run : box5498_10_gram67_left.bind (run row5498Orientation.signs 23 0x21b6b184b2747483b453425381525142435142517285b3655142653242515320512042b8b495b583506365325387) = box5498_10_gram68_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x21b6b184b2747483b453425381525142435142517285b3655142653242515320512042b8b495b583506365325387 box5498_10_gram68_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x21b6b184b2747483b453425381525142435142517285b365514265324251 box5498_10_gram68_run8_eq (box5498_10_gram68_run16_eq))

def box5498_10_gram68 : Tree 12 := .close 23 0x21b6b184b2747483b453425381525142435142517285b3655142653242515320512042b8b495b583506365325387
private theorem box5498_10_gram68_checked : box5498_10_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram68_run (by decide +kernel)

private def box5498_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram67_right.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381538776b3b283718381736582b3828632))).map Grid.toRows)
private def box5498_10_gram69_run0 : Option (Grid 12) := box5498_10_gram69_run0Rows.map Grid.ofRows
private theorem box5498_10_gram69_run0_eq : (box5498_10_gram67_right.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381538776b3b283718381736582b3828632)) = box5498_10_gram69_run0 := by decide +kernel

private def box5498_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram69_run0.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381))).map Grid.toRows)
private def box5498_10_gram69_run8 : Option (Grid 12) := box5498_10_gram69_run8Rows.map Grid.ofRows
private theorem box5498_10_gram69_run8_eq : (box5498_10_gram69_run0.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381)) = box5498_10_gram69_run8 := by decide +kernel

private def box5498_10_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram69_run8.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3))).map Grid.toRows)
private def box5498_10_gram69_run16 : Option (Grid 12) := box5498_10_gram69_run16Rows.map Grid.ofRows
private theorem box5498_10_gram69_run16_eq : (box5498_10_gram69_run8.bind (run row5498Orientation.signs 8 0x2143435242717431432142b85387728575b3)) = box5498_10_gram69_run16 := by decide +kernel

private def box5498_10_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram69_run16.bind (run row5498Orientation.signs 1 0x2143))).map Grid.toRows)
private def box5498_10_gram69_run24 : Option (Grid 12) := box5498_10_gram69_run24Rows.map Grid.ofRows
private theorem box5498_10_gram69_run24_eq : (box5498_10_gram69_run16.bind (run row5498Orientation.signs 1 0x2143)) = box5498_10_gram69_run24 := by decide +kernel

private theorem box5498_10_gram69_run : box5498_10_gram67_right.bind (run row5498Orientation.signs 25 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381538776b3b283718381736582b3828632) = box5498_10_gram69_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381538776b3b283718381736582b3828632 box5498_10_gram69_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381 box5498_10_gram69_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x2143435242717431432142b85387728575b3 box5498_10_gram69_run16_eq (box5498_10_gram69_run24_eq)))

def box5498_10_gram69 : Tree 12 := .close 25 0x2143435242717431432142b85387728575b3b58342837163b453b582b36253624381538776b3b283718381736582b3828632
private theorem box5498_10_gram69_checked : box5498_10_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram69_run (by decide +kernel)

def box5498_10_gram67 : Tree 12 := .split 6 0x75b053625062b58265828632 3 8 (137605048961452) box5498_10_gram68 box5498_10_gram69
private theorem box5498_10_gram67_checked : box5498_10_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram67_run box5498_10_gram67_left_eq box5498_10_gram67_right_eq box5498_10_gram68_checked box5498_10_gram69_checked

def box5498_10_gram65 : Tree 12 := .split 15 0x32107163b062506260322130321076b36582b36221303210b28386322130 2 8 (-184920933208459) box5498_10_gram66 box5498_10_gram67
private theorem box5498_10_gram65_checked : box5498_10_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram65_run box5498_10_gram65_left_eq box5498_10_gram65_right_eq box5498_10_gram66_checked box5498_10_gram67_checked

def box5498_10_gram57 : Tree 12 := .split 0 0x0 2 3 (84284520455914) box5498_10_gram58 box5498_10_gram65
private theorem box5498_10_gram57_checked : box5498_10_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram57_run box5498_10_gram57_left_eq box5498_10_gram57_right_eq box5498_10_gram58_checked box5498_10_gram65_checked

private def box5498_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram56_right.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163))).map Grid.toRows)
private def box5498_10_gram70_run0 : Option (Grid 12) := box5498_10_gram70_run0Rows.map Grid.ofRows
private theorem box5498_10_gram70_run0_eq : (box5498_10_gram56_right.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163)) = box5498_10_gram70_run0 := by decide +kernel

private def box5498_10_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram70_run0.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062))).map Grid.toRows)
private def box5498_10_gram70_run8 : Option (Grid 12) := box5498_10_gram70_run8Rows.map Grid.ofRows
private theorem box5498_10_gram70_run8_eq : (box5498_10_gram70_run0.bind (run row5498Orientation.signs 8 0xb07440317480b470431040b74387b49580b3b562b062)) = box5498_10_gram70_run8 := by decide +kernel

private def box5498_10_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram70_run8.bind (run row5498Orientation.signs 3 0xb07440317480))).map Grid.toRows)
private def box5498_10_gram70_run16 : Option (Grid 12) := box5498_10_gram70_run16Rows.map Grid.ofRows
private theorem box5498_10_gram70_run16_eq : (box5498_10_gram70_run8.bind (run row5498Orientation.signs 3 0xb07440317480)) = box5498_10_gram70_run16 := by decide +kernel

private theorem box5498_10_gram70_run : box5498_10_gram56_right.bind (run row5498Orientation.signs 19 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163) = box5498_10_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163 box5498_10_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 3 0xb07440317480b470431040b74387b49580b3b562b062 box5498_10_gram70_run8_eq (box5498_10_gram70_run16_eq))

def box5498_10_gram70 : Tree 12 := .close 19 0xb07440317480b470431040b74387b49580b3b562b062806274814031b3874387b28371838163
private theorem box5498_10_gram70_checked : box5498_10_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram70_run (by decide +kernel)

def box5498_10_gram56 : Tree 12 := .split 1 0x8652 3 8 (160244914980893) box5498_10_gram57 box5498_10_gram70
private theorem box5498_10_gram56_checked : box5498_10_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram56_run box5498_10_gram56_left_eq box5498_10_gram56_right_eq box5498_10_gram57_checked box5498_10_gram70_checked

private theorem box5498_10_gram71_run : box5498_10_gram55_right.bind (run row5498Orientation.signs 0 0x0) = box5498_10_gram55_right :=
  run_from_zero row5498Orientation.signs 0 box5498_10_gram55_right

private def box5498_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram55_right 0 0 3 8 (160244914980893) false).map Grid.toRows)
private def box5498_10_gram71_left : Option (Grid 12) := box5498_10_gram71_leftRows.map Grid.ofRows
private theorem box5498_10_gram71_left_eq : splitChild? row5498Orientation.signs box5498_10_gram55_right 0 0 3 8 (160244914980893) false = box5498_10_gram71_left := by decide +kernel

private def box5498_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram55_right 0 0 3 8 (160244914980893) true).map Grid.toRows)
private def box5498_10_gram71_right : Option (Grid 12) := box5498_10_gram71_rightRows.map Grid.ofRows
private theorem box5498_10_gram71_right_eq : splitChild? row5498Orientation.signs box5498_10_gram55_right 0 0 3 8 (160244914980893) true = box5498_10_gram71_right := by decide +kernel

private def box5498_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram71_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_10_gram72_run0 : Option (Grid 12) := box5498_10_gram72_run0Rows.map Grid.ofRows
private theorem box5498_10_gram72_run0_eq : (box5498_10_gram71_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_10_gram72_run0 := by decide +kernel

private theorem box5498_10_gram72_run : box5498_10_gram71_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_10_gram72_run0 :=
  box5498_10_gram72_run0_eq

private def box5498_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram72_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5498_10_gram72_left : Option (Grid 12) := box5498_10_gram72_leftRows.map Grid.ofRows
private theorem box5498_10_gram72_left_eq : splitChild? row5498Orientation.signs box5498_10_gram72_run0 0 0 2 3 (84284520455914) false = box5498_10_gram72_left := by decide +kernel

private def box5498_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram72_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5498_10_gram72_right : Option (Grid 12) := box5498_10_gram72_rightRows.map Grid.ofRows
private theorem box5498_10_gram72_right_eq : splitChild? row5498Orientation.signs box5498_10_gram72_run0 0 0 2 3 (84284520455914) true = box5498_10_gram72_right := by decide +kernel

private def box5498_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram72_left.bind (run row5498Orientation.signs 8 0x4381213081628632326172316130213060323261613021306032))).map Grid.toRows)
private def box5498_10_gram73_run0 : Option (Grid 12) := box5498_10_gram73_run0Rows.map Grid.ofRows
private theorem box5498_10_gram73_run0_eq : (box5498_10_gram72_left.bind (run row5498Orientation.signs 8 0x4381213081628632326172316130213060323261613021306032)) = box5498_10_gram73_run0 := by decide +kernel

private def box5498_10_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram73_run0.bind (run row5498Orientation.signs 5 0x43812130816286323261))).map Grid.toRows)
private def box5498_10_gram73_run8 : Option (Grid 12) := box5498_10_gram73_run8Rows.map Grid.ofRows
private theorem box5498_10_gram73_run8_eq : (box5498_10_gram73_run0.bind (run row5498Orientation.signs 5 0x43812130816286323261)) = box5498_10_gram73_run8 := by decide +kernel

private theorem box5498_10_gram73_run : box5498_10_gram72_left.bind (run row5498Orientation.signs 13 0x4381213081628632326172316130213060323261613021306032) = box5498_10_gram73_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x4381213081628632326172316130213060323261613021306032 box5498_10_gram73_run0_eq (box5498_10_gram73_run8_eq)

private def box5498_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram73_run8 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box5498_10_gram73_left : Option (Grid 12) := box5498_10_gram73_leftRows.map Grid.ofRows
private theorem box5498_10_gram73_left_eq : splitChild? row5498Orientation.signs box5498_10_gram73_run8 0 0 2 8 (-139059443395828) false = box5498_10_gram73_left := by decide +kernel

private def box5498_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram73_run8 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box5498_10_gram73_right : Option (Grid 12) := box5498_10_gram73_rightRows.map Grid.ofRows
private theorem box5498_10_gram73_right_eq : splitChild? row5498Orientation.signs box5498_10_gram73_run8 0 0 2 8 (-139059443395828) true = box5498_10_gram73_right := by decide +kernel

private def box5498_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram73_left.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b173713275407285748340314321754074834283403143215062438142b8b286658281628632))).map Grid.toRows)
private def box5498_10_gram74_run0 : Option (Grid 12) := box5498_10_gram74_run0Rows.map Grid.ofRows
private theorem box5498_10_gram74_run0_eq : (box5498_10_gram73_left.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b173713275407285748340314321754074834283403143215062438142b8b286658281628632)) = box5498_10_gram74_run0 := by decide +kernel

private def box5498_10_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram74_run0.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b1737132754072857483403143217540748342834031))).map Grid.toRows)
private def box5498_10_gram74_run8 : Option (Grid 12) := box5498_10_gram74_run8Rows.map Grid.ofRows
private theorem box5498_10_gram74_run8_eq : (box5498_10_gram74_run0.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b1737132754072857483403143217540748342834031)) = box5498_10_gram74_run8 := by decide +kernel

private def box5498_10_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram74_run8.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b17371327540))).map Grid.toRows)
private def box5498_10_gram74_run16 : Option (Grid 12) := box5498_10_gram74_run16Rows.map Grid.ofRows
private theorem box5498_10_gram74_run16_eq : (box5498_10_gram74_run8.bind (run row5498Orientation.signs 8 0xb763b372b27172617621b1877285b17371327540)) = box5498_10_gram74_run16 := by decide +kernel

private def box5498_10_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram74_run16.bind (run row5498Orientation.signs 2 0xb763b372))).map Grid.toRows)
private def box5498_10_gram74_run24 : Option (Grid 12) := box5498_10_gram74_run24Rows.map Grid.ofRows
private theorem box5498_10_gram74_run24_eq : (box5498_10_gram74_run16.bind (run row5498Orientation.signs 2 0xb763b372)) = box5498_10_gram74_run24 := by decide +kernel

private theorem box5498_10_gram74_run : box5498_10_gram73_left.bind (run row5498Orientation.signs 26 0xb763b372b27172617621b1877285b173713275407285748340314321754074834283403143215062438142b8b286658281628632) = box5498_10_gram74_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0xb763b372b27172617621b1877285b173713275407285748340314321754074834283403143215062438142b8b286658281628632 box5498_10_gram74_run0_eq (run_from_eq row5498Orientation.signs 8 10 0xb763b372b27172617621b1877285b1737132754072857483403143217540748342834031 box5498_10_gram74_run8_eq (run_from_eq row5498Orientation.signs 8 2 0xb763b372b27172617621b1877285b17371327540 box5498_10_gram74_run16_eq (box5498_10_gram74_run24_eq)))

def box5498_10_gram74 : Tree 12 := .close 26 0xb763b372b27172617621b1877285b173713275407285748340314321754074834283403143215062438142b8b286658281628632
private theorem box5498_10_gram74_checked : box5498_10_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram74_run (by decide +kernel)

private def box5498_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram73_right.bind (run row5498Orientation.signs 8 0x75435382438254728372437274525342427172417421432174804210713280314031432142b8b28672854285816280628632))).map Grid.toRows)
private def box5498_10_gram75_run0 : Option (Grid 12) := box5498_10_gram75_run0Rows.map Grid.ofRows
private theorem box5498_10_gram75_run0_eq : (box5498_10_gram73_right.bind (run row5498Orientation.signs 8 0x75435382438254728372437274525342427172417421432174804210713280314031432142b8b28672854285816280628632)) = box5498_10_gram75_run0 := by decide +kernel

private def box5498_10_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram75_run0.bind (run row5498Orientation.signs 8 0x75435382438254728372437274525342427172417421432174804210713280314031))).map Grid.toRows)
private def box5498_10_gram75_run8 : Option (Grid 12) := box5498_10_gram75_run8Rows.map Grid.ofRows
private theorem box5498_10_gram75_run8_eq : (box5498_10_gram75_run0.bind (run row5498Orientation.signs 8 0x75435382438254728372437274525342427172417421432174804210713280314031)) = box5498_10_gram75_run8 := by decide +kernel

private def box5498_10_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram75_run8.bind (run row5498Orientation.signs 8 0x754353824382547283724372745253424271))).map Grid.toRows)
private def box5498_10_gram75_run16 : Option (Grid 12) := box5498_10_gram75_run16Rows.map Grid.ofRows
private theorem box5498_10_gram75_run16_eq : (box5498_10_gram75_run8.bind (run row5498Orientation.signs 8 0x754353824382547283724372745253424271)) = box5498_10_gram75_run16 := by decide +kernel

private def box5498_10_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram75_run16.bind (run row5498Orientation.signs 1 0x7543))).map Grid.toRows)
private def box5498_10_gram75_run24 : Option (Grid 12) := box5498_10_gram75_run24Rows.map Grid.ofRows
private theorem box5498_10_gram75_run24_eq : (box5498_10_gram75_run16.bind (run row5498Orientation.signs 1 0x7543)) = box5498_10_gram75_run24 := by decide +kernel

private theorem box5498_10_gram75_run : box5498_10_gram73_right.bind (run row5498Orientation.signs 25 0x75435382438254728372437274525342427172417421432174804210713280314031432142b8b28672854285816280628632) = box5498_10_gram75_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x75435382438254728372437274525342427172417421432174804210713280314031432142b8b28672854285816280628632 box5498_10_gram75_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x75435382438254728372437274525342427172417421432174804210713280314031 box5498_10_gram75_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x754353824382547283724372745253424271 box5498_10_gram75_run16_eq (box5498_10_gram75_run24_eq)))

def box5498_10_gram75 : Tree 12 := .close 25 0x75435382438254728372437274525342427172417421432174804210713280314031432142b8b28672854285816280628632
private theorem box5498_10_gram75_checked : box5498_10_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram75_run (by decide +kernel)

def box5498_10_gram73 : Tree 12 := .split 13 0x4381213081628632326172316130213060323261613021306032 2 8 (-139059443395828) box5498_10_gram74 box5498_10_gram75
private theorem box5498_10_gram73_checked : box5498_10_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram73_run box5498_10_gram73_left_eq box5498_10_gram73_right_eq box5498_10_gram74_checked box5498_10_gram75_checked

private def box5498_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram72_right.bind (run row5498Orientation.signs 8 0x403143817231816286322130321021303210213032102130))).map Grid.toRows)
private def box5498_10_gram76_run0 : Option (Grid 12) := box5498_10_gram76_run0Rows.map Grid.ofRows
private theorem box5498_10_gram76_run0_eq : (box5498_10_gram72_right.bind (run row5498Orientation.signs 8 0x403143817231816286322130321021303210213032102130)) = box5498_10_gram76_run0 := by decide +kernel

private def box5498_10_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram76_run0.bind (run row5498Orientation.signs 4 0x4031438172318162))).map Grid.toRows)
private def box5498_10_gram76_run8 : Option (Grid 12) := box5498_10_gram76_run8Rows.map Grid.ofRows
private theorem box5498_10_gram76_run8_eq : (box5498_10_gram76_run0.bind (run row5498Orientation.signs 4 0x4031438172318162)) = box5498_10_gram76_run8 := by decide +kernel

private theorem box5498_10_gram76_run : box5498_10_gram72_right.bind (run row5498Orientation.signs 12 0x403143817231816286322130321021303210213032102130) = box5498_10_gram76_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x403143817231816286322130321021303210213032102130 box5498_10_gram76_run0_eq (box5498_10_gram76_run8_eq)

private def box5498_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram76_run8 0 0 2 8 (-139059443395828) false).map Grid.toRows)
private def box5498_10_gram76_left : Option (Grid 12) := box5498_10_gram76_leftRows.map Grid.ofRows
private theorem box5498_10_gram76_left_eq : splitChild? row5498Orientation.signs box5498_10_gram76_run8 0 0 2 8 (-139059443395828) false = box5498_10_gram76_left := by decide +kernel

private def box5498_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_10_gram76_run8 0 0 2 8 (-139059443395828) true).map Grid.toRows)
private def box5498_10_gram76_right : Option (Grid 12) := box5498_10_gram76_rightRows.map Grid.ofRows
private theorem box5498_10_gram76_right_eq : splitChild? row5498Orientation.signs box5498_10_gram76_run8 0 0 2 8 (-139059443395828) true = box5498_10_gram76_right := by decide +kernel

private def box5498_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram76_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582))).map Grid.toRows)
private def box5498_10_gram77_run0 : Option (Grid 12) := box5498_10_gram77_run0Rows.map Grid.ofRows
private theorem box5498_10_gram77_run0_eq : (box5498_10_gram76_left.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582)) = box5498_10_gram77_run0 := by decide +kernel

private def box5498_10_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram77_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210))).map Grid.toRows)
private def box5498_10_gram77_run8 : Option (Grid 12) := box5498_10_gram77_run8Rows.map Grid.ofRows
private theorem box5498_10_gram77_run8_eq : (box5498_10_gram77_run0.bind (run row5498Orientation.signs 8 0x54324321423042b85387754353424321b47042304210)) = box5498_10_gram77_run8 := by decide +kernel

private def box5498_10_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram77_run8.bind (run row5498Orientation.signs 3 0x543243214230))).map Grid.toRows)
private def box5498_10_gram77_run16 : Option (Grid 12) := box5498_10_gram77_run16Rows.map Grid.ofRows
private theorem box5498_10_gram77_run16_eq : (box5498_10_gram77_run8.bind (run row5498Orientation.signs 3 0x543243214230)) = box5498_10_gram77_run16 := by decide +kernel

private theorem box5498_10_gram77_run : box5498_10_gram76_left.bind (run row5498Orientation.signs 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582) = box5498_10_gram77_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582 box5498_10_gram77_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x54324321423042b85387754353424321b47042304210 box5498_10_gram77_run8_eq (box5498_10_gram77_run16_eq))

def box5498_10_gram77 : Tree 12 := .close 19 0x54324321423042b85387754353424321b4704230421074835362b0624031432142b8b2836582
private theorem box5498_10_gram77_checked : box5498_10_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box5498_10_gram77_run (by decide +kernel)

private def box5498_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram76_right.bind (run row5498Orientation.signs 8 0x7432742143214270423042b8b48772857584748340318321432142b8b286816286324210))).map Grid.toRows)
private def box5498_10_gram78_run0 : Option (Grid 12) := box5498_10_gram78_run0Rows.map Grid.ofRows
private theorem box5498_10_gram78_run0_eq : (box5498_10_gram76_right.bind (run row5498Orientation.signs 8 0x7432742143214270423042b8b48772857584748340318321432142b8b286816286324210)) = box5498_10_gram78_run0 := by decide +kernel

private def box5498_10_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram78_run0.bind (run row5498Orientation.signs 8 0x7432742143214270423042b8b487728575847483))).map Grid.toRows)
private def box5498_10_gram78_run8 : Option (Grid 12) := box5498_10_gram78_run8Rows.map Grid.ofRows
private theorem box5498_10_gram78_run8_eq : (box5498_10_gram78_run0.bind (run row5498Orientation.signs 8 0x7432742143214270423042b8b487728575847483)) = box5498_10_gram78_run8 := by decide +kernel

private def box5498_10_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram78_run8.bind (run row5498Orientation.signs 2 0x74327421))).map Grid.toRows)
private def box5498_10_gram78_run16 : Option (Grid 12) := box5498_10_gram78_run16Rows.map Grid.ofRows
private theorem box5498_10_gram78_run16_eq : (box5498_10_gram78_run8.bind (run row5498Orientation.signs 2 0x74327421)) = box5498_10_gram78_run16 := by decide +kernel

private theorem box5498_10_gram78_run : box5498_10_gram76_right.bind (run row5498Orientation.signs 18 0x7432742143214270423042b8b48772857584748340318321432142b8b286816286324210) = box5498_10_gram78_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x7432742143214270423042b8b48772857584748340318321432142b8b286816286324210 box5498_10_gram78_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x7432742143214270423042b8b487728575847483 box5498_10_gram78_run8_eq (box5498_10_gram78_run16_eq))

def box5498_10_gram78 : Tree 12 := .close 18 0x7432742143214270423042b8b48772857584748340318321432142b8b286816286324210
private theorem box5498_10_gram78_checked : box5498_10_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram78_run (by decide +kernel)

def box5498_10_gram76 : Tree 12 := .split 12 0x403143817231816286322130321021303210213032102130 2 8 (-139059443395828) box5498_10_gram77 box5498_10_gram78
private theorem box5498_10_gram76_checked : box5498_10_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram72_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram76_run box5498_10_gram76_left_eq box5498_10_gram76_right_eq box5498_10_gram77_checked box5498_10_gram78_checked

def box5498_10_gram72 : Tree 12 := .split 2 0x53877183 2 3 (84284520455914) box5498_10_gram73 box5498_10_gram76
private theorem box5498_10_gram72_checked : box5498_10_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box5498_10_gram72_run box5498_10_gram72_left_eq box5498_10_gram72_right_eq box5498_10_gram73_checked box5498_10_gram76_checked

private def box5498_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram71_right.bind (run row5498Orientation.signs 8 0x6320321021b6b1846173b47076b3b06274814031b3874387b28371838163))).map Grid.toRows)
private def box5498_10_gram79_run0 : Option (Grid 12) := box5498_10_gram79_run0Rows.map Grid.ofRows
private theorem box5498_10_gram79_run0_eq : (box5498_10_gram71_right.bind (run row5498Orientation.signs 8 0x6320321021b6b1846173b47076b3b06274814031b3874387b28371838163)) = box5498_10_gram79_run0 := by decide +kernel

private def box5498_10_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_10_gram79_run0.bind (run row5498Orientation.signs 7 0x6320321021b6b1846173b47076b3))).map Grid.toRows)
private def box5498_10_gram79_run8 : Option (Grid 12) := box5498_10_gram79_run8Rows.map Grid.ofRows
private theorem box5498_10_gram79_run8_eq : (box5498_10_gram79_run0.bind (run row5498Orientation.signs 7 0x6320321021b6b1846173b47076b3)) = box5498_10_gram79_run8 := by decide +kernel

private theorem box5498_10_gram79_run : box5498_10_gram71_right.bind (run row5498Orientation.signs 15 0x6320321021b6b1846173b47076b3b06274814031b3874387b28371838163) = box5498_10_gram79_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x6320321021b6b1846173b47076b3b06274814031b3874387b28371838163 box5498_10_gram79_run0_eq (box5498_10_gram79_run8_eq)

def box5498_10_gram79 : Tree 12 := .close 15 0x6320321021b6b1846173b47076b3b06274814031b3874387b28371838163
private theorem box5498_10_gram79_checked : box5498_10_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram71_right = true :=
  Tree.checkToFrom_close_eq box5498_10_gram79_run (by decide +kernel)

def box5498_10_gram71 : Tree 12 := .split 0 0x0 3 8 (160244914980893) box5498_10_gram72 box5498_10_gram79
private theorem box5498_10_gram71_checked : box5498_10_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram71_run box5498_10_gram71_left_eq box5498_10_gram71_right_eq box5498_10_gram72_checked box5498_10_gram79_checked

def box5498_10_gram55 : Tree 12 := .split 0 0x0 2 8 (-161990188302143) box5498_10_gram56 box5498_10_gram71
theorem box5498_10_gram55_checked : box5498_10_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_10_gram55_run box5498_10_gram55_left_eq box5498_10_gram55_right_eq box5498_10_gram56_checked box5498_10_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

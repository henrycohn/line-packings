module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram800_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_22_gram801_run0 : Option (Grid 12) := box12112_22_gram801_run0Rows.map Grid.ofRows
private theorem box12112_22_gram801_run0_eq : (box12112_22_gram800_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_22_gram801_run0 := by decide +kernel

private theorem box12112_22_gram801_run : box12112_22_gram800_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_22_gram801_run0 :=
  box12112_22_gram801_run0_eq

private def box12112_22_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram801_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram801_left : Option (Grid 12) := box12112_22_gram801_leftRows.map Grid.ofRows
private theorem box12112_22_gram801_left_eq : splitChild? row12112Orientation.signs box12112_22_gram801_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram801_left := by decide +kernel

private def box12112_22_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram801_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram801_right : Option (Grid 12) := box12112_22_gram801_rightRows.map Grid.ofRows
private theorem box12112_22_gram801_right_eq : splitChild? row12112Orientation.signs box12112_22_gram801_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram801_right := by decide +kernel

private theorem box12112_22_gram802_run : box12112_22_gram801_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram801_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram801_left

private def box12112_22_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram801_left 0 0 2 3 (57612450279459) false).map Grid.toRows)
private def box12112_22_gram802_left : Option (Grid 12) := box12112_22_gram802_leftRows.map Grid.ofRows
private theorem box12112_22_gram802_left_eq : splitChild? row12112Orientation.signs box12112_22_gram801_left 0 0 2 3 (57612450279459) false = box12112_22_gram802_left := by decide +kernel

private def box12112_22_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram801_left 0 0 2 3 (57612450279459) true).map Grid.toRows)
private def box12112_22_gram802_right : Option (Grid 12) := box12112_22_gram802_rightRows.map Grid.ofRows
private theorem box12112_22_gram802_right_eq : splitChild? row12112Orientation.signs box12112_22_gram801_left 0 0 2 3 (57612450279459) true = box12112_22_gram802_right := by decide +kernel

private def box12112_22_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram802_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_22_gram803_run0 : Option (Grid 12) := box12112_22_gram803_run0Rows.map Grid.ofRows
private theorem box12112_22_gram803_run0_eq : (box12112_22_gram802_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram803_run0 := by decide +kernel

private theorem box12112_22_gram803_run : box12112_22_gram802_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram803_run0 :=
  box12112_22_gram803_run0_eq

private def box12112_22_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram803_run0 0 0 3 6 (42124539886282) false).map Grid.toRows)
private def box12112_22_gram803_left : Option (Grid 12) := box12112_22_gram803_leftRows.map Grid.ofRows
private theorem box12112_22_gram803_left_eq : splitChild? row12112Orientation.signs box12112_22_gram803_run0 0 0 3 6 (42124539886282) false = box12112_22_gram803_left := by decide +kernel

private def box12112_22_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram803_run0 0 0 3 6 (42124539886282) true).map Grid.toRows)
private def box12112_22_gram803_right : Option (Grid 12) := box12112_22_gram803_rightRows.map Grid.ofRows
private theorem box12112_22_gram803_right_eq : splitChild? row12112Orientation.signs box12112_22_gram803_run0 0 0 3 6 (42124539886282) true = box12112_22_gram803_right := by decide +kernel

private def box12112_22_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram803_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b1328132613251322130a3b7b387a8b5a265b873b863b563b2636532b13053863286b3767683826381635163b06363826082863251628652653261326032))).map Grid.toRows)
private def box12112_22_gram804_run0 : Option (Grid 12) := box12112_22_gram804_run0Rows.map Grid.ofRows
private theorem box12112_22_gram804_run0_eq : (box12112_22_gram803_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b1328132613251322130a3b7b387a8b5a265b873b863b563b2636532b13053863286b3767683826381635163b06363826082863251628652653261326032)) = box12112_22_gram804_run0 := by decide +kernel

private def box12112_22_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram804_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b863b563a653))).map Grid.toRows)
private def box12112_22_gram804_run32 : Option (Grid 12) := box12112_22_gram804_run32Rows.map Grid.ofRows
private theorem box12112_22_gram804_run32_eq : (box12112_22_gram804_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a186a8b5b1a5b873b863b563a653)) = box12112_22_gram804_run32 := by decide +kernel

private theorem box12112_22_gram804_run : box12112_22_gram803_left.bind (run row12112Orientation.signs 41 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b1328132613251322130a3b7b387a8b5a265b873b863b563b2636532b13053863286b3767683826381635163b06363826082863251628652653261326032) = box12112_22_gram804_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b1328132613251322130a3b7b387a8b5a265b873b863b563b2636532b13053863286b3767683826381635163b06363826082863251628652653261326032 box12112_22_gram804_run0_eq (box12112_22_gram804_run32_eq)

def box12112_22_gram804 : Tree 12 := .close 41 0x51baa1b8a186a8b5b1a5b873b863b563a653a182b1328132613251322130a3b7b387a8b5a265b873b863b563b2636532b13053863286b3767683826381635163b06363826082863251628652653261326032
private theorem box12112_22_gram804_checked : box12112_22_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram803_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram804_run (by decide +kernel)

private def box12112_22_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram803_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_22_gram805_run0 : Option (Grid 12) := box12112_22_gram805_run0Rows.map Grid.ofRows
private theorem box12112_22_gram805_run0_eq : (box12112_22_gram803_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_22_gram805_run0 := by decide +kernel

private theorem box12112_22_gram805_run : box12112_22_gram803_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_22_gram805_run0 :=
  box12112_22_gram805_run0_eq

def box12112_22_gram805 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_22_gram805_checked : box12112_22_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram803_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram805_run (by decide +kernel)

def box12112_22_gram803 : Tree 12 := .split 1 0x2130 3 6 (42124539886282) box12112_22_gram804 box12112_22_gram805
private theorem box12112_22_gram803_checked : box12112_22_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram802_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram803_run box12112_22_gram803_left_eq box12112_22_gram803_right_eq box12112_22_gram804_checked box12112_22_gram805_checked

private theorem box12112_22_gram806_run : box12112_22_gram802_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram802_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram802_right

private def box12112_22_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram802_right 0 0 3 6 (42124539886282) false).map Grid.toRows)
private def box12112_22_gram806_left : Option (Grid 12) := box12112_22_gram806_leftRows.map Grid.ofRows
private theorem box12112_22_gram806_left_eq : splitChild? row12112Orientation.signs box12112_22_gram802_right 0 0 3 6 (42124539886282) false = box12112_22_gram806_left := by decide +kernel

private def box12112_22_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram802_right 0 0 3 6 (42124539886282) true).map Grid.toRows)
private def box12112_22_gram806_right : Option (Grid 12) := box12112_22_gram806_rightRows.map Grid.ofRows
private theorem box12112_22_gram806_right_eq : splitChild? row12112Orientation.signs box12112_22_gram802_right 0 0 3 6 (42124539886282) true = box12112_22_gram806_right := by decide +kernel

private def box12112_22_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram806_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_22_gram807_run0 : Option (Grid 12) := box12112_22_gram807_run0Rows.map Grid.ofRows
private theorem box12112_22_gram807_run0_eq : (box12112_22_gram806_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_22_gram807_run0 := by decide +kernel

private theorem box12112_22_gram807_run : box12112_22_gram806_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_22_gram807_run0 :=
  box12112_22_gram807_run0_eq

private def box12112_22_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram807_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram807_left : Option (Grid 12) := box12112_22_gram807_leftRows.map Grid.ofRows
private theorem box12112_22_gram807_left_eq : splitChild? row12112Orientation.signs box12112_22_gram807_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram807_left := by decide +kernel

private def box12112_22_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram807_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram807_right : Option (Grid 12) := box12112_22_gram807_rightRows.map Grid.ofRows
private theorem box12112_22_gram807_right_eq : splitChild? row12112Orientation.signs box12112_22_gram807_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram807_right := by decide +kernel

private theorem box12112_22_gram808_run : box12112_22_gram807_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram807_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram807_left

private def box12112_22_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram807_left 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram808_left : Option (Grid 12) := box12112_22_gram808_leftRows.map Grid.ofRows
private theorem box12112_22_gram808_left_eq : splitChild? row12112Orientation.signs box12112_22_gram807_left 0 0 2 3 (73670690216640) false = box12112_22_gram808_left := by decide +kernel

private def box12112_22_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram807_left 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram808_right : Option (Grid 12) := box12112_22_gram808_rightRows.map Grid.ofRows
private theorem box12112_22_gram808_right_eq : splitChild? row12112Orientation.signs box12112_22_gram807_left 0 0 2 3 (73670690216640) true = box12112_22_gram808_right := by decide +kernel

private def box12112_22_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram808_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_22_gram809_run0 : Option (Grid 12) := box12112_22_gram809_run0Rows.map Grid.ofRows
private theorem box12112_22_gram809_run0_eq : (box12112_22_gram808_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_22_gram809_run0 := by decide +kernel

private theorem box12112_22_gram809_run : box12112_22_gram808_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_22_gram809_run0 :=
  box12112_22_gram809_run0_eq

private def box12112_22_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram809_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram809_left : Option (Grid 12) := box12112_22_gram809_leftRows.map Grid.ofRows
private theorem box12112_22_gram809_left_eq : splitChild? row12112Orientation.signs box12112_22_gram809_run0 0 0 3 6 (30273693016142) false = box12112_22_gram809_left := by decide +kernel

private def box12112_22_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram809_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram809_right : Option (Grid 12) := box12112_22_gram809_rightRows.map Grid.ofRows
private theorem box12112_22_gram809_right_eq : splitChild? row12112Orientation.signs box12112_22_gram809_run0 0 0 3 6 (30273693016142) true = box12112_22_gram809_right := by decide +kernel

private def box12112_22_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram809_left.bind (run row12112Orientation.signs 29 0xa285b2637263a8b576b3b873b863b563b372b263726376b3b372b263b3726532513253867283b263726365325386b37676838163863265326132))).map Grid.toRows)
private def box12112_22_gram810_run0 : Option (Grid 12) := box12112_22_gram810_run0Rows.map Grid.ofRows
private theorem box12112_22_gram810_run0_eq : (box12112_22_gram809_left.bind (run row12112Orientation.signs 29 0xa285b2637263a8b576b3b873b863b563b372b263726376b3b372b263b3726532513253867283b263726365325386b37676838163863265326132)) = box12112_22_gram810_run0 := by decide +kernel

private theorem box12112_22_gram810_run : box12112_22_gram809_left.bind (run row12112Orientation.signs 29 0xa285b2637263a8b576b3b873b863b563b372b263726376b3b372b263b3726532513253867283b263726365325386b37676838163863265326132) = box12112_22_gram810_run0 :=
  box12112_22_gram810_run0_eq

private def box12112_22_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram810_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram810_left : Option (Grid 12) := box12112_22_gram810_leftRows.map Grid.ofRows
private theorem box12112_22_gram810_left_eq : splitChild? row12112Orientation.signs box12112_22_gram810_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram810_left := by decide +kernel

private def box12112_22_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram810_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram810_right : Option (Grid 12) := box12112_22_gram810_rightRows.map Grid.ofRows
private theorem box12112_22_gram810_right_eq : splitChild? row12112Orientation.signs box12112_22_gram810_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram810_right := by decide +kernel

private theorem box12112_22_gram811_run : box12112_22_gram810_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram810_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram810_left

private def box12112_22_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram810_left 0 0 2 3 (65641570248049) false).map Grid.toRows)
private def box12112_22_gram811_left : Option (Grid 12) := box12112_22_gram811_leftRows.map Grid.ofRows
private theorem box12112_22_gram811_left_eq : splitChild? row12112Orientation.signs box12112_22_gram810_left 0 0 2 3 (65641570248049) false = box12112_22_gram811_left := by decide +kernel

private def box12112_22_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram810_left 0 0 2 3 (65641570248049) true).map Grid.toRows)
private def box12112_22_gram811_right : Option (Grid 12) := box12112_22_gram811_rightRows.map Grid.ofRows
private theorem box12112_22_gram811_right_eq : splitChild? row12112Orientation.signs box12112_22_gram810_left 0 0 2 3 (65641570248049) true = box12112_22_gram811_right := by decide +kernel

private def box12112_22_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram811_left.bind (run row12112Orientation.signs 7 0xb1a5a19491825182b13281322130))).map Grid.toRows)
private def box12112_22_gram812_run0 : Option (Grid 12) := box12112_22_gram812_run0Rows.map Grid.ofRows
private theorem box12112_22_gram812_run0_eq : (box12112_22_gram811_left.bind (run row12112Orientation.signs 7 0xb1a5a19491825182b13281322130)) = box12112_22_gram812_run0 := by decide +kernel

private theorem box12112_22_gram812_run : box12112_22_gram811_left.bind (run row12112Orientation.signs 7 0xb1a5a19491825182b13281322130) = box12112_22_gram812_run0 :=
  box12112_22_gram812_run0_eq

def box12112_22_gram812 : Tree 12 := .close 7 0xb1a5a19491825182b13281322130
private theorem box12112_22_gram812_checked : box12112_22_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram812_run (by decide +kernel)

private def box12112_22_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram811_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b132813251322130))).map Grid.toRows)
private def box12112_22_gram813_run0 : Option (Grid 12) := box12112_22_gram813_run0Rows.map Grid.ofRows
private theorem box12112_22_gram813_run0_eq : (box12112_22_gram811_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b132813251322130)) = box12112_22_gram813_run0 := by decide +kernel

private theorem box12112_22_gram813_run : box12112_22_gram811_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b132813251322130) = box12112_22_gram813_run0 :=
  box12112_22_gram813_run0_eq

def box12112_22_gram813 : Tree 12 := .close 10 0xb1a5a194b563538291825182b132813251322130
private theorem box12112_22_gram813_checked : box12112_22_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram813_run (by decide +kernel)

def box12112_22_gram811 : Tree 12 := .split 0 0x0 2 3 (65641570248049) box12112_22_gram812 box12112_22_gram813
private theorem box12112_22_gram811_checked : box12112_22_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram811_run box12112_22_gram811_left_eq box12112_22_gram811_right_eq box12112_22_gram812_checked box12112_22_gram813_checked

private def box12112_22_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram810_right.bind (run row12112Orientation.signs 21 0x6154548242b184616451425151ba54969586b1a5a194b5636582538291825182b372a1528632b1328132))).map Grid.toRows)
private def box12112_22_gram814_run0 : Option (Grid 12) := box12112_22_gram814_run0Rows.map Grid.ofRows
private theorem box12112_22_gram814_run0_eq : (box12112_22_gram810_right.bind (run row12112Orientation.signs 21 0x6154548242b184616451425151ba54969586b1a5a194b5636582538291825182b372a1528632b1328132)) = box12112_22_gram814_run0 := by decide +kernel

private theorem box12112_22_gram814_run : box12112_22_gram810_right.bind (run row12112Orientation.signs 21 0x6154548242b184616451425151ba54969586b1a5a194b5636582538291825182b372a1528632b1328132) = box12112_22_gram814_run0 :=
  box12112_22_gram814_run0_eq

def box12112_22_gram814 : Tree 12 := .close 21 0x6154548242b184616451425151ba54969586b1a5a194b5636582538291825182b372a1528632b1328132
private theorem box12112_22_gram814_checked : box12112_22_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram814_run (by decide +kernel)

def box12112_22_gram810 : Tree 12 := .split 29 0xa285b2637263a8b576b3b873b863b563b372b263726376b3b372b263b3726532513253867283b263726365325386b37676838163863265326132 2 8 (-105357406632723) box12112_22_gram811 box12112_22_gram814
private theorem box12112_22_gram810_checked : box12112_22_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram809_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram810_run box12112_22_gram810_left_eq box12112_22_gram810_right_eq box12112_22_gram811_checked box12112_22_gram814_checked

private def box12112_22_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram809_right.bind (run row12112Orientation.signs 32 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563b26343b2b372513242515496a8b5b873b863b563b263b37295865386b263b3726532813251325386b27676837283726381638063863276838652653261326032))).map Grid.toRows)
private def box12112_22_gram815_run0 : Option (Grid 12) := box12112_22_gram815_run0Rows.map Grid.ofRows
private theorem box12112_22_gram815_run0_eq : (box12112_22_gram809_right.bind (run row12112Orientation.signs 32 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563b26343b2b372513242515496a8b5b873b863b563b263b37295865386b263b3726532813251325386b27676837283726381638063863276838652653261326032)) = box12112_22_gram815_run0 := by decide +kernel

private def box12112_22_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram815_run0.bind (run row12112Orientation.signs 23 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563))).map Grid.toRows)
private def box12112_22_gram815_run32 : Option (Grid 12) := box12112_22_gram815_run32Rows.map Grid.ofRows
private theorem box12112_22_gram815_run32_eq : (box12112_22_gram815_run0.bind (run row12112Orientation.signs 23 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563)) = box12112_22_gram815_run32 := by decide +kernel

private theorem box12112_22_gram815_run : box12112_22_gram809_right.bind (run row12112Orientation.signs 55 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563b26343b2b372513242515496a8b5b873b863b563b263b37295865386b263b3726532813251325386b27676837283726381638063863276838652653261326032) = box12112_22_gram815_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563b26343b2b372513242515496a8b5b873b863b563b263b37295865386b263b3726532813251325386b27676837283726381638063863276838652653261326032 box12112_22_gram815_run0_eq (box12112_22_gram815_run32_eq)

def box12112_22_gram815 : Tree 12 := .close 55 0xb142b432428184314321421042a54081546140316480431051ba43b2b372a1526532b13242514031a2b8b873b563b26343b2b372513242515496a8b5b873b863b563b263b37295865386b263b3726532813251325386b27676837283726381638063863276838652653261326032
private theorem box12112_22_gram815_checked : box12112_22_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram809_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram815_run (by decide +kernel)

def box12112_22_gram809 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (30273693016142) box12112_22_gram810 box12112_22_gram815
private theorem box12112_22_gram809_checked : box12112_22_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram808_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram809_run box12112_22_gram809_left_eq box12112_22_gram809_right_eq box12112_22_gram810_checked box12112_22_gram815_checked

private def box12112_22_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram808_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130))).map Grid.toRows)
private def box12112_22_gram816_run0 : Option (Grid 12) := box12112_22_gram816_run0Rows.map Grid.ofRows
private theorem box12112_22_gram816_run0_eq : (box12112_22_gram808_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130)) = box12112_22_gram816_run0 := by decide +kernel

private theorem box12112_22_gram816_run : box12112_22_gram808_right.bind (run row12112Orientation.signs 8 0x92717283b16286526132513272302130) = box12112_22_gram816_run0 :=
  box12112_22_gram816_run0_eq

private def box12112_22_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram816_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram816_left : Option (Grid 12) := box12112_22_gram816_leftRows.map Grid.ofRows
private theorem box12112_22_gram816_left_eq : splitChild? row12112Orientation.signs box12112_22_gram816_run0 0 0 3 6 (30273693016142) false = box12112_22_gram816_left := by decide +kernel

private def box12112_22_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram816_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram816_right : Option (Grid 12) := box12112_22_gram816_rightRows.map Grid.ofRows
private theorem box12112_22_gram816_right_eq : splitChild? row12112Orientation.signs box12112_22_gram816_run0 0 0 3 6 (30273693016142) true = box12112_22_gram816_right := by decide +kernel

private def box12112_22_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram816_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_22_gram817_run0 : Option (Grid 12) := box12112_22_gram817_run0Rows.map Grid.ofRows
private theorem box12112_22_gram817_run0_eq : (box12112_22_gram816_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_22_gram817_run0 := by decide +kernel

private theorem box12112_22_gram817_run : box12112_22_gram816_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_22_gram817_run0 :=
  box12112_22_gram817_run0_eq

private def box12112_22_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram817_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram817_left : Option (Grid 12) := box12112_22_gram817_leftRows.map Grid.ofRows
private theorem box12112_22_gram817_left_eq : splitChild? row12112Orientation.signs box12112_22_gram817_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram817_left := by decide +kernel

private def box12112_22_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram817_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram817_right : Option (Grid 12) := box12112_22_gram817_rightRows.map Grid.ofRows
private theorem box12112_22_gram817_right_eq : splitChild? row12112Orientation.signs box12112_22_gram817_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram817_right := by decide +kernel

private def box12112_22_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram817_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132))).map Grid.toRows)
private def box12112_22_gram818_run0 : Option (Grid 12) := box12112_22_gram818_run0Rows.map Grid.ofRows
private theorem box12112_22_gram818_run0_eq : (box12112_22_gram817_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132)) = box12112_22_gram818_run0 := by decide +kernel

private theorem box12112_22_gram818_run : box12112_22_gram817_left.bind (run row12112Orientation.signs 9 0x907172857063752176837283918386328132) = box12112_22_gram818_run0 :=
  box12112_22_gram818_run0_eq

private def box12112_22_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram818_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram818_left : Option (Grid 12) := box12112_22_gram818_leftRows.map Grid.ofRows
private theorem box12112_22_gram818_left_eq : splitChild? row12112Orientation.signs box12112_22_gram818_run0 0 0 2 3 (81699810185230) false = box12112_22_gram818_left := by decide +kernel

private def box12112_22_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram818_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram818_right : Option (Grid 12) := box12112_22_gram818_rightRows.map Grid.ofRows
private theorem box12112_22_gram818_right_eq : splitChild? row12112Orientation.signs box12112_22_gram818_run0 0 0 2 3 (81699810185230) true = box12112_22_gram818_right := by decide +kernel

private def box12112_22_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram818_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b26353829362))).map Grid.toRows)
private def box12112_22_gram819_run0 : Option (Grid 12) := box12112_22_gram819_run0Rows.map Grid.ofRows
private theorem box12112_22_gram819_run0_eq : (box12112_22_gram818_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b26353829362)) = box12112_22_gram819_run0 := by decide +kernel

private theorem box12112_22_gram819_run : box12112_22_gram818_left.bind (run row12112Orientation.signs 23 0x21b7b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b26353829362) = box12112_22_gram819_run0 :=
  box12112_22_gram819_run0_eq

def box12112_22_gram819 : Tree 12 := .close 23 0x21b7b1a5a194b563b263a9825182b37281329271a2518173b263b372653271325132a19472839183b26353829362
private theorem box12112_22_gram819_checked : box12112_22_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram818_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram819_run (by decide +kernel)

private def box12112_22_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram818_right.bind (run row12112Orientation.signs 21 0x916464916430918381639362403143219286439186904210918393629062863281326132603292712130))).map Grid.toRows)
private def box12112_22_gram820_run0 : Option (Grid 12) := box12112_22_gram820_run0Rows.map Grid.ofRows
private theorem box12112_22_gram820_run0_eq : (box12112_22_gram818_right.bind (run row12112Orientation.signs 21 0x916464916430918381639362403143219286439186904210918393629062863281326132603292712130)) = box12112_22_gram820_run0 := by decide +kernel

private theorem box12112_22_gram820_run : box12112_22_gram818_right.bind (run row12112Orientation.signs 21 0x916464916430918381639362403143219286439186904210918393629062863281326132603292712130) = box12112_22_gram820_run0 :=
  box12112_22_gram820_run0_eq

def box12112_22_gram820 : Tree 12 := .close 21 0x916464916430918381639362403143219286439186904210918393629062863281326132603292712130
private theorem box12112_22_gram820_checked : box12112_22_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram818_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram820_run (by decide +kernel)

def box12112_22_gram818 : Tree 12 := .split 9 0x907172857063752176837283918386328132 2 3 (81699810185230) box12112_22_gram819 box12112_22_gram820
private theorem box12112_22_gram818_checked : box12112_22_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram817_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram818_run box12112_22_gram818_left_eq box12112_22_gram818_right_eq box12112_22_gram819_checked box12112_22_gram820_checked

private def box12112_22_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram817_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_22_gram821_run0 : Option (Grid 12) := box12112_22_gram821_run0Rows.map Grid.ofRows
private theorem box12112_22_gram821_run0_eq : (box12112_22_gram817_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632768386528152653251325382)) = box12112_22_gram821_run0 := by decide +kernel

private theorem box12112_22_gram821_run : box12112_22_gram817_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632768386528152653251325382) = box12112_22_gram821_run0 :=
  box12112_22_gram821_run0_eq

private def box12112_22_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram821_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram821_left : Option (Grid 12) := box12112_22_gram821_leftRows.map Grid.ofRows
private theorem box12112_22_gram821_left_eq : splitChild? row12112Orientation.signs box12112_22_gram821_run0 0 0 2 3 (81699810185230) false = box12112_22_gram821_left := by decide +kernel

private def box12112_22_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram821_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram821_right : Option (Grid 12) := box12112_22_gram821_rightRows.map Grid.ofRows
private theorem box12112_22_gram821_right_eq : splitChild? row12112Orientation.signs box12112_22_gram821_run0 0 0 2 3 (81699810185230) true = box12112_22_gram821_right := by decide +kernel

private def box12112_22_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram821_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b372813251322130))).map Grid.toRows)
private def box12112_22_gram822_run0 : Option (Grid 12) := box12112_22_gram822_run0Rows.map Grid.ofRows
private theorem box12112_22_gram822_run0_eq : (box12112_22_gram821_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b372813251322130)) = box12112_22_gram822_run0 := by decide +kernel

private theorem box12112_22_gram822_run : box12112_22_gram821_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b372813251322130) = box12112_22_gram822_run0 :=
  box12112_22_gram822_run0_eq

def box12112_22_gram822 : Tree 12 := .close 12 0x21b7b1a5a19472837183b56391825182b372813251322130
private theorem box12112_22_gram822_checked : box12112_22_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram821_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram822_run (by decide +kernel)

private def box12112_22_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram821_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3729362813251322130))).map Grid.toRows)
private def box12112_22_gram823_run0 : Option (Grid 12) := box12112_22_gram823_run0Rows.map Grid.ofRows
private theorem box12112_22_gram823_run0_eq : (box12112_22_gram821_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3729362813251322130)) = box12112_22_gram823_run0 := by decide +kernel

private theorem box12112_22_gram823_run : box12112_22_gram821_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194728391837183b563b26365825182b3729362813251322130) = box12112_22_gram823_run0 :=
  box12112_22_gram823_run0_eq

def box12112_22_gram823 : Tree 12 := .close 15 0x21b7b1a5a194728391837183b563b26365825182b3729362813251322130
private theorem box12112_22_gram823_checked : box12112_22_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram821_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram823_run (by decide +kernel)

def box12112_22_gram821 : Tree 12 := .split 14 0xb263b372b263b3767683728372638632768386528152653251325382 2 3 (81699810185230) box12112_22_gram822 box12112_22_gram823
private theorem box12112_22_gram821_checked : box12112_22_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram817_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram821_run box12112_22_gram821_left_eq box12112_22_gram821_right_eq box12112_22_gram822_checked box12112_22_gram823_checked

def box12112_22_gram817 : Tree 12 := .split 3 0x936290626032 2 8 (-105357406632723) box12112_22_gram818 box12112_22_gram821
private theorem box12112_22_gram817_checked : box12112_22_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram816_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram817_run box12112_22_gram817_left_eq box12112_22_gram817_right_eq box12112_22_gram818_checked box12112_22_gram821_checked

private theorem box12112_22_gram824_run : box12112_22_gram816_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram816_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram816_right

private def box12112_22_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram816_right 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram824_left : Option (Grid 12) := box12112_22_gram824_leftRows.map Grid.ofRows
private theorem box12112_22_gram824_left_eq : splitChild? row12112Orientation.signs box12112_22_gram816_right 0 0 2 8 (-105357406632723) false = box12112_22_gram824_left := by decide +kernel

private def box12112_22_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram816_right 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram824_right : Option (Grid 12) := box12112_22_gram824_rightRows.map Grid.ofRows
private theorem box12112_22_gram824_right_eq : splitChild? row12112Orientation.signs box12112_22_gram816_right 0 0 2 8 (-105357406632723) true = box12112_22_gram824_right := by decide +kernel

private def box12112_22_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram824_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_22_gram825_run0 : Option (Grid 12) := box12112_22_gram825_run0Rows.map Grid.ofRows
private theorem box12112_22_gram825_run0_eq : (box12112_22_gram824_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_22_gram825_run0 := by decide +kernel

private theorem box12112_22_gram825_run : box12112_22_gram824_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_22_gram825_run0 :=
  box12112_22_gram825_run0_eq

private def box12112_22_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram825_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram825_left : Option (Grid 12) := box12112_22_gram825_leftRows.map Grid.ofRows
private theorem box12112_22_gram825_left_eq : splitChild? row12112Orientation.signs box12112_22_gram825_run0 0 0 2 3 (81699810185230) false = box12112_22_gram825_left := by decide +kernel

private def box12112_22_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram825_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram825_right : Option (Grid 12) := box12112_22_gram825_rightRows.map Grid.ofRows
private theorem box12112_22_gram825_right_eq : splitChild? row12112Orientation.signs box12112_22_gram825_run0 0 0 2 3 (81699810185230) true = box12112_22_gram825_right := by decide +kernel

private def box12112_22_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram825_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9825182b372b17281329271a2518173b263b372653271325132a19472839183b2635382936281322130))).map Grid.toRows)
private def box12112_22_gram826_run0 : Option (Grid 12) := box12112_22_gram826_run0Rows.map Grid.ofRows
private theorem box12112_22_gram826_run0_eq : (box12112_22_gram825_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9825182b372b17281329271a2518173b263b372653271325132a19472839183b2635382936281322130)) = box12112_22_gram826_run0 := by decide +kernel

private theorem box12112_22_gram826_run : box12112_22_gram825_left.bind (run row12112Orientation.signs 24 0xb1a5a194b563a9825182b372b17281329271a2518173b263b372653271325132a19472839183b2635382936281322130) = box12112_22_gram826_run0 :=
  box12112_22_gram826_run0_eq

def box12112_22_gram826 : Tree 12 := .close 24 0xb1a5a194b563a9825182b372b17281329271a2518173b263b372653271325132a19472839183b2635382936281322130
private theorem box12112_22_gram826_checked : box12112_22_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram825_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram826_run (by decide +kernel)

private def box12112_22_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram825_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918393628132613251322130))).map Grid.toRows)
private def box12112_22_gram827_run0 : Option (Grid 12) := box12112_22_gram827_run0Rows.map Grid.ofRows
private theorem box12112_22_gram827_run0_eq : (box12112_22_gram825_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918393628132613251322130)) = box12112_22_gram827_run0 := by decide +kernel

private theorem box12112_22_gram827_run : box12112_22_gram825_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918393628132613251322130) = box12112_22_gram827_run0 :=
  box12112_22_gram827_run0_eq

def box12112_22_gram827 : Tree 12 := .close 13 0x6194643040314321439142514210918393628132613251322130
private theorem box12112_22_gram827_checked : box12112_22_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram825_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram827_run (by decide +kernel)

def box12112_22_gram825 : Tree 12 := .split 3 0x728575217283 2 3 (81699810185230) box12112_22_gram826 box12112_22_gram827
private theorem box12112_22_gram825_checked : box12112_22_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram824_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram825_run box12112_22_gram825_left_eq box12112_22_gram825_right_eq box12112_22_gram826_checked box12112_22_gram827_checked

private def box12112_22_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram824_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b2767683728372638632768386528152653251325382))).map Grid.toRows)
private def box12112_22_gram828_run0 : Option (Grid 12) := box12112_22_gram828_run0Rows.map Grid.ofRows
private theorem box12112_22_gram828_run0_eq : (box12112_22_gram824_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b2767683728372638632768386528152653251325382)) = box12112_22_gram828_run0 := by decide +kernel

private theorem box12112_22_gram828_run : box12112_22_gram824_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b2767683728372638632768386528152653251325382) = box12112_22_gram828_run0 :=
  box12112_22_gram828_run0_eq

private def box12112_22_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram828_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram828_left : Option (Grid 12) := box12112_22_gram828_leftRows.map Grid.ofRows
private theorem box12112_22_gram828_left_eq : splitChild? row12112Orientation.signs box12112_22_gram828_run0 0 0 2 3 (81699810185230) false = box12112_22_gram828_left := by decide +kernel

private def box12112_22_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram828_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram828_right : Option (Grid 12) := box12112_22_gram828_rightRows.map Grid.ofRows
private theorem box12112_22_gram828_right_eq : splitChild? row12112Orientation.signs box12112_22_gram828_run0 0 0 2 3 (81699810185230) true = box12112_22_gram828_right := by decide +kernel

private def box12112_22_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram828_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130))).map Grid.toRows)
private def box12112_22_gram829_run0 : Option (Grid 12) := box12112_22_gram829_run0Rows.map Grid.ofRows
private theorem box12112_22_gram829_run0_eq : (box12112_22_gram828_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130)) = box12112_22_gram829_run0 := by decide +kernel

private theorem box12112_22_gram829_run : box12112_22_gram828_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130) = box12112_22_gram829_run0 :=
  box12112_22_gram829_run0_eq

def box12112_22_gram829 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130
private theorem box12112_22_gram829_checked : box12112_22_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram828_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram829_run (by decide +kernel)

private def box12112_22_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram828_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_22_gram830_run0 : Option (Grid 12) := box12112_22_gram830_run0Rows.map Grid.ofRows
private theorem box12112_22_gram830_run0_eq : (box12112_22_gram828_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130)) = box12112_22_gram830_run0 := by decide +kernel

private theorem box12112_22_gram830_run : box12112_22_gram828_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130) = box12112_22_gram830_run0 :=
  box12112_22_gram830_run0_eq

def box12112_22_gram830 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3726532813251322130
private theorem box12112_22_gram830_checked : box12112_22_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram830_run (by decide +kernel)

def box12112_22_gram828 : Tree 12 := .split 15 0xb263b372b263b372b2767683728372638632768386528152653251325382 2 3 (81699810185230) box12112_22_gram829 box12112_22_gram830
private theorem box12112_22_gram828_checked : box12112_22_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram824_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram828_run box12112_22_gram828_left_eq box12112_22_gram828_right_eq box12112_22_gram829_checked box12112_22_gram830_checked

def box12112_22_gram824 : Tree 12 := .split 0 0x0 2 8 (-105357406632723) box12112_22_gram825 box12112_22_gram828
private theorem box12112_22_gram824_checked : box12112_22_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram816_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram824_run box12112_22_gram824_left_eq box12112_22_gram824_right_eq box12112_22_gram825_checked box12112_22_gram828_checked

def box12112_22_gram816 : Tree 12 := .split 8 0x92717283b16286526132513272302130 3 6 (30273693016142) box12112_22_gram817 box12112_22_gram824
private theorem box12112_22_gram816_checked : box12112_22_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram808_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram816_run box12112_22_gram816_left_eq box12112_22_gram816_right_eq box12112_22_gram817_checked box12112_22_gram824_checked

def box12112_22_gram808 : Tree 12 := .split 0 0x0 2 3 (73670690216640) box12112_22_gram809 box12112_22_gram816
private theorem box12112_22_gram808_checked : box12112_22_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram807_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram808_run box12112_22_gram808_left_eq box12112_22_gram808_right_eq box12112_22_gram809_checked box12112_22_gram816_checked

private def box12112_22_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram807_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_22_gram831_run0 : Option (Grid 12) := box12112_22_gram831_run0Rows.map Grid.ofRows
private theorem box12112_22_gram831_run0_eq : (box12112_22_gram807_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_22_gram831_run0 := by decide +kernel

private theorem box12112_22_gram831_run : box12112_22_gram807_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_22_gram831_run0 :=
  box12112_22_gram831_run0_eq

private def box12112_22_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram831_run0 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram831_left : Option (Grid 12) := box12112_22_gram831_leftRows.map Grid.ofRows
private theorem box12112_22_gram831_left_eq : splitChild? row12112Orientation.signs box12112_22_gram831_run0 0 0 2 3 (73670690216640) false = box12112_22_gram831_left := by decide +kernel

private def box12112_22_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram831_run0 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram831_right : Option (Grid 12) := box12112_22_gram831_rightRows.map Grid.ofRows
private theorem box12112_22_gram831_right_eq : splitChild? row12112Orientation.signs box12112_22_gram831_run0 0 0 2 3 (73670690216640) true = box12112_22_gram831_right := by decide +kernel

private def box12112_22_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram831_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_22_gram832_run0 : Option (Grid 12) := box12112_22_gram832_run0Rows.map Grid.ofRows
private theorem box12112_22_gram832_run0_eq : (box12112_22_gram831_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_22_gram832_run0 := by decide +kernel

private theorem box12112_22_gram832_run : box12112_22_gram831_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_22_gram832_run0 :=
  box12112_22_gram832_run0_eq

def box12112_22_gram832 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_22_gram832_checked : box12112_22_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram831_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram832_run (by decide +kernel)

private def box12112_22_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram831_right.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b263b162813261322130))).map Grid.toRows)
private def box12112_22_gram833_run0 : Option (Grid 12) := box12112_22_gram833_run0Rows.map Grid.ofRows
private theorem box12112_22_gram833_run0_eq : (box12112_22_gram831_right.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b263b162813261322130)) = box12112_22_gram833_run0 := by decide +kernel

private def box12112_22_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram833_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532))).map Grid.toRows)
private def box12112_22_gram833_run32 : Option (Grid 12) := box12112_22_gram833_run32Rows.map Grid.ofRows
private theorem box12112_22_gram833_run32_eq : (box12112_22_gram833_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532)) = box12112_22_gram833_run32 := by decide +kernel

private theorem box12112_22_gram833_run : box12112_22_gram831_right.bind (run row12112Orientation.signs 47 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b263b162813261322130) = box12112_22_gram833_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b263b162813261322130 box12112_22_gram833_run0_eq (box12112_22_gram833_run32_eq)

private def box12112_22_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram833_run32 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram833_left : Option (Grid 12) := box12112_22_gram833_leftRows.map Grid.ofRows
private theorem box12112_22_gram833_left_eq : splitChild? row12112Orientation.signs box12112_22_gram833_run32 0 0 3 6 (30273693016142) false = box12112_22_gram833_left := by decide +kernel

private def box12112_22_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram833_run32 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram833_right : Option (Grid 12) := box12112_22_gram833_rightRows.map Grid.ofRows
private theorem box12112_22_gram833_right_eq : splitChild? row12112Orientation.signs box12112_22_gram833_run32 0 0 3 6 (30273693016142) true = box12112_22_gram833_right := by decide +kernel

private def box12112_22_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram833_left.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b8636532))).map Grid.toRows)
private def box12112_22_gram834_run0 : Option (Grid 12) := box12112_22_gram834_run0Rows.map Grid.ofRows
private theorem box12112_22_gram834_run0_eq : (box12112_22_gram833_left.bind (run row12112Orientation.signs 32 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b8636532)) = box12112_22_gram834_run0 := by decide +kernel

private def box12112_22_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram834_run0.bind (run row12112Orientation.signs 1 0x3241))).map Grid.toRows)
private def box12112_22_gram834_run32 : Option (Grid 12) := box12112_22_gram834_run32Rows.map Grid.ofRows
private theorem box12112_22_gram834_run32_eq : (box12112_22_gram834_run0.bind (run row12112Orientation.signs 1 0x3241)) = box12112_22_gram834_run32 := by decide +kernel

private theorem box12112_22_gram834_run : box12112_22_gram833_left.bind (run row12112Orientation.signs 33 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b8636532) = box12112_22_gram834_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b8636532 box12112_22_gram834_run0_eq (box12112_22_gram834_run32_eq)

def box12112_22_gram834 : Tree 12 := .close 33 0x324142a543b2425151baa2b8b38754969586a8b542a5b873b863b563b263a1526532b1325132a2b8b3875386a8b5b873b863b563b2636532b3875386b873b8636532
private theorem box12112_22_gram834_checked : box12112_22_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram833_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram834_run (by decide +kernel)

private def box12112_22_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram833_right.bind (run row12112Orientation.signs 7 0x8194918284619286816386326132))).map Grid.toRows)
private def box12112_22_gram835_run0 : Option (Grid 12) := box12112_22_gram835_run0Rows.map Grid.ofRows
private theorem box12112_22_gram835_run0_eq : (box12112_22_gram833_right.bind (run row12112Orientation.signs 7 0x8194918284619286816386326132)) = box12112_22_gram835_run0 := by decide +kernel

private theorem box12112_22_gram835_run : box12112_22_gram833_right.bind (run row12112Orientation.signs 7 0x8194918284619286816386326132) = box12112_22_gram835_run0 :=
  box12112_22_gram835_run0_eq

def box12112_22_gram835 : Tree 12 := .close 7 0x8194918284619286816386326132
private theorem box12112_22_gram835_checked : box12112_22_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram833_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram835_run (by decide +kernel)

def box12112_22_gram833 : Tree 12 := .split 47 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b263b162813261322130 3 6 (30273693016142) box12112_22_gram834 box12112_22_gram835
private theorem box12112_22_gram833_checked : box12112_22_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram831_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram833_run box12112_22_gram833_left_eq box12112_22_gram833_right_eq box12112_22_gram834_checked box12112_22_gram835_checked

def box12112_22_gram831 : Tree 12 := .split 1 0x8652 2 3 (73670690216640) box12112_22_gram832 box12112_22_gram833
private theorem box12112_22_gram831_checked : box12112_22_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram807_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram831_run box12112_22_gram831_left_eq box12112_22_gram831_right_eq box12112_22_gram832_checked box12112_22_gram833_checked

def box12112_22_gram807 : Tree 12 := .split 4 0x5120506365326032 2 8 (-93948630028777) box12112_22_gram808 box12112_22_gram831
private theorem box12112_22_gram807_checked : box12112_22_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram806_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram807_run box12112_22_gram807_left_eq box12112_22_gram807_right_eq box12112_22_gram808_checked box12112_22_gram831_checked

private def box12112_22_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram806_right.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_22_gram836_run0 : Option (Grid 12) := box12112_22_gram836_run0Rows.map Grid.ofRows
private theorem box12112_22_gram836_run0_eq : (box12112_22_gram806_right.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_22_gram836_run0 := by decide +kernel

private theorem box12112_22_gram836_run : box12112_22_gram806_right.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_22_gram836_run0 :=
  box12112_22_gram836_run0_eq

private def box12112_22_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram836_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram836_left : Option (Grid 12) := box12112_22_gram836_leftRows.map Grid.ofRows
private theorem box12112_22_gram836_left_eq : splitChild? row12112Orientation.signs box12112_22_gram836_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram836_left := by decide +kernel

private def box12112_22_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram836_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram836_right : Option (Grid 12) := box12112_22_gram836_rightRows.map Grid.ofRows
private theorem box12112_22_gram836_right_eq : splitChild? row12112Orientation.signs box12112_22_gram836_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram836_right := by decide +kernel

private theorem box12112_22_gram837_run : box12112_22_gram836_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram836_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram836_left

private def box12112_22_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram836_left 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram837_left : Option (Grid 12) := box12112_22_gram837_leftRows.map Grid.ofRows
private theorem box12112_22_gram837_left_eq : splitChild? row12112Orientation.signs box12112_22_gram836_left 0 0 2 3 (73670690216640) false = box12112_22_gram837_left := by decide +kernel

private def box12112_22_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram836_left 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram837_right : Option (Grid 12) := box12112_22_gram837_rightRows.map Grid.ofRows
private theorem box12112_22_gram837_right_eq : splitChild? row12112Orientation.signs box12112_22_gram836_left 0 0 2 3 (73670690216640) true = box12112_22_gram837_right := by decide +kernel

private def box12112_22_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram837_left.bind (run row12112Orientation.signs 9 0x9163936292717263b1628652653261322130))).map Grid.toRows)
private def box12112_22_gram838_run0 : Option (Grid 12) := box12112_22_gram838_run0Rows.map Grid.ofRows
private theorem box12112_22_gram838_run0_eq : (box12112_22_gram837_left.bind (run row12112Orientation.signs 9 0x9163936292717263b1628652653261322130)) = box12112_22_gram838_run0 := by decide +kernel

private theorem box12112_22_gram838_run : box12112_22_gram837_left.bind (run row12112Orientation.signs 9 0x9163936292717263b1628652653261322130) = box12112_22_gram838_run0 :=
  box12112_22_gram838_run0_eq

private def box12112_22_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram838_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram838_left : Option (Grid 12) := box12112_22_gram838_leftRows.map Grid.ofRows
private theorem box12112_22_gram838_left_eq : splitChild? row12112Orientation.signs box12112_22_gram838_run0 0 0 3 6 (53975386756422) false = box12112_22_gram838_left := by decide +kernel

private def box12112_22_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram838_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram838_right : Option (Grid 12) := box12112_22_gram838_rightRows.map Grid.ofRows
private theorem box12112_22_gram838_right_eq : splitChild? row12112Orientation.signs box12112_22_gram838_run0 0 0 3 6 (53975386756422) true = box12112_22_gram838_right := by decide +kernel

private def box12112_22_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram838_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4828452a15242b15461425151baa2b854969586a186a8b5b1a5b863b563b263b372b172a6326532713251325386a1947283b263726391626532813253869286b3767683816386326132))).map Grid.toRows)
private def box12112_22_gram839_run0 : Option (Grid 12) := box12112_22_gram839_run0Rows.map Grid.ofRows
private theorem box12112_22_gram839_run0_eq : (box12112_22_gram838_left.bind (run row12112Orientation.signs 32 0xb1a4a154b4828452a15242b15461425151baa2b854969586a186a8b5b1a5b863b563b263b372b172a6326532713251325386a1947283b263726391626532813253869286b3767683816386326132)) = box12112_22_gram839_run0 := by decide +kernel

private def box12112_22_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram839_run0.bind (run row12112Orientation.signs 7 0xb1a4a154b4828452a15242b15461))).map Grid.toRows)
private def box12112_22_gram839_run32 : Option (Grid 12) := box12112_22_gram839_run32Rows.map Grid.ofRows
private theorem box12112_22_gram839_run32_eq : (box12112_22_gram839_run0.bind (run row12112Orientation.signs 7 0xb1a4a154b4828452a15242b15461)) = box12112_22_gram839_run32 := by decide +kernel

private theorem box12112_22_gram839_run : box12112_22_gram838_left.bind (run row12112Orientation.signs 39 0xb1a4a154b4828452a15242b15461425151baa2b854969586a186a8b5b1a5b863b563b263b372b172a6326532713251325386a1947283b263726391626532813253869286b3767683816386326132) = box12112_22_gram839_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a154b4828452a15242b15461425151baa2b854969586a186a8b5b1a5b863b563b263b372b172a6326532713251325386a1947283b263726391626532813253869286b3767683816386326132 box12112_22_gram839_run0_eq (box12112_22_gram839_run32_eq)

def box12112_22_gram839 : Tree 12 := .close 39 0xb1a4a154b4828452a15242b15461425151baa2b854969586a186a8b5b1a5b863b563b263b372b172a6326532713251325386a1947283b263726391626532813253869286b3767683816386326132
private theorem box12112_22_gram839_checked : box12112_22_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram838_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram839_run (by decide +kernel)

private def box12112_22_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram838_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3726532713251325386b276a194768372837263916286329271728576837563865265326132))).map Grid.toRows)
private def box12112_22_gram840_run0 : Option (Grid 12) := box12112_22_gram840_run0Rows.map Grid.ofRows
private theorem box12112_22_gram840_run0_eq : (box12112_22_gram838_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3726532713251325386b276a194768372837263916286329271728576837563865265326132)) = box12112_22_gram840_run0 := by decide +kernel

private theorem box12112_22_gram840_run : box12112_22_gram838_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3726532713251325386b276a194768372837263916286329271728576837563865265326132) = box12112_22_gram840_run0 :=
  box12112_22_gram840_run0_eq

def box12112_22_gram840 : Tree 12 := .close 23 0x21b7b1a5b563b263b3726532713251325386b276a194768372837263916286329271728576837563865265326132
private theorem box12112_22_gram840_checked : box12112_22_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram838_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram840_run (by decide +kernel)

def box12112_22_gram838 : Tree 12 := .split 9 0x9163936292717263b1628652653261322130 3 6 (53975386756422) box12112_22_gram839 box12112_22_gram840
private theorem box12112_22_gram838_checked : box12112_22_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram837_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram838_run box12112_22_gram838_left_eq box12112_22_gram838_right_eq box12112_22_gram839_checked box12112_22_gram840_checked

private def box12112_22_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram837_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130))).map Grid.toRows)
private def box12112_22_gram841_run0 : Option (Grid 12) := box12112_22_gram841_run0Rows.map Grid.ofRows
private theorem box12112_22_gram841_run0_eq : (box12112_22_gram837_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130)) = box12112_22_gram841_run0 := by decide +kernel

private theorem box12112_22_gram841_run : box12112_22_gram837_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130) = box12112_22_gram841_run0 :=
  box12112_22_gram841_run0_eq

private def box12112_22_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram841_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram841_left : Option (Grid 12) := box12112_22_gram841_leftRows.map Grid.ofRows
private theorem box12112_22_gram841_left_eq : splitChild? row12112Orientation.signs box12112_22_gram841_run0 0 0 3 6 (53975386756422) false = box12112_22_gram841_left := by decide +kernel

private def box12112_22_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram841_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram841_right : Option (Grid 12) := box12112_22_gram841_rightRows.map Grid.ofRows
private theorem box12112_22_gram841_right_eq : splitChild? row12112Orientation.signs box12112_22_gram841_run0 0 0 3 6 (53975386756422) true = box12112_22_gram841_right := by decide +kernel

private theorem box12112_22_gram842_run : box12112_22_gram841_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram841_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram841_left

private def box12112_22_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram841_left 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram842_left : Option (Grid 12) := box12112_22_gram842_leftRows.map Grid.ofRows
private theorem box12112_22_gram842_left_eq : splitChild? row12112Orientation.signs box12112_22_gram841_left 0 0 2 8 (-105357406632723) false = box12112_22_gram842_left := by decide +kernel

private def box12112_22_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram841_left 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram842_right : Option (Grid 12) := box12112_22_gram842_rightRows.map Grid.ofRows
private theorem box12112_22_gram842_right_eq : splitChild? row12112Orientation.signs box12112_22_gram841_left 0 0 2 8 (-105357406632723) true = box12112_22_gram842_right := by decide +kernel

private def box12112_22_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram842_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_22_gram843_run0 : Option (Grid 12) := box12112_22_gram843_run0Rows.map Grid.ofRows
private theorem box12112_22_gram843_run0_eq : (box12112_22_gram842_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_22_gram843_run0 := by decide +kernel

private theorem box12112_22_gram843_run : box12112_22_gram842_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_22_gram843_run0 :=
  box12112_22_gram843_run0_eq

private def box12112_22_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram843_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram843_left : Option (Grid 12) := box12112_22_gram843_leftRows.map Grid.ofRows
private theorem box12112_22_gram843_left_eq : splitChild? row12112Orientation.signs box12112_22_gram843_run0 0 0 2 3 (81699810185230) false = box12112_22_gram843_left := by decide +kernel

private def box12112_22_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram843_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram843_right : Option (Grid 12) := box12112_22_gram843_rightRows.map Grid.ofRows
private theorem box12112_22_gram843_right_eq : splitChild? row12112Orientation.signs box12112_22_gram843_run0 0 0 2 3 (81699810185230) true = box12112_22_gram843_right := by decide +kernel

private def box12112_22_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram843_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5b563b263b372b172653271325132a19472839183b263538293628152813251322130))).map Grid.toRows)
private def box12112_22_gram844_run0 : Option (Grid 12) := box12112_22_gram844_run0Rows.map Grid.ofRows
private theorem box12112_22_gram844_run0_eq : (box12112_22_gram843_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5b563b263b372b172653271325132a19472839183b263538293628152813251322130)) = box12112_22_gram844_run0 := by decide +kernel

private theorem box12112_22_gram844_run : box12112_22_gram843_left.bind (run row12112Orientation.signs 22 0xb372b36272b1b271b1a5b563b263b372b172653271325132a19472839183b263538293628152813251322130) = box12112_22_gram844_run0 :=
  box12112_22_gram844_run0_eq

def box12112_22_gram844 : Tree 12 := .close 22 0xb372b36272b1b271b1a5b563b263b372b172653271325132a19472839183b263538293628152813251322130
private theorem box12112_22_gram844_checked : box12112_22_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram844_run (by decide +kernel)

private def box12112_22_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram843_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130))).map Grid.toRows)
private def box12112_22_gram845_run0 : Option (Grid 12) := box12112_22_gram845_run0Rows.map Grid.ofRows
private theorem box12112_22_gram845_run0_eq : (box12112_22_gram843_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130)) = box12112_22_gram845_run0 := by decide +kernel

private theorem box12112_22_gram845_run : box12112_22_gram843_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130) = box12112_22_gram845_run0 :=
  box12112_22_gram845_run0_eq

def box12112_22_gram845 : Tree 12 := .close 12 0x619464304031432143914210918393628132613260322130
private theorem box12112_22_gram845_checked : box12112_22_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram843_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram845_run (by decide +kernel)

def box12112_22_gram843 : Tree 12 := .split 3 0x728575217283 2 3 (81699810185230) box12112_22_gram844 box12112_22_gram845
private theorem box12112_22_gram843_checked : box12112_22_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram842_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram843_run box12112_22_gram843_left_eq box12112_22_gram843_right_eq box12112_22_gram844_checked box12112_22_gram845_checked

private def box12112_22_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram842_right.bind (run row12112Orientation.signs 12 0xb372b263b372b26372837263768386528152653251325382))).map Grid.toRows)
private def box12112_22_gram846_run0 : Option (Grid 12) := box12112_22_gram846_run0Rows.map Grid.ofRows
private theorem box12112_22_gram846_run0_eq : (box12112_22_gram842_right.bind (run row12112Orientation.signs 12 0xb372b263b372b26372837263768386528152653251325382)) = box12112_22_gram846_run0 := by decide +kernel

private theorem box12112_22_gram846_run : box12112_22_gram842_right.bind (run row12112Orientation.signs 12 0xb372b263b372b26372837263768386528152653251325382) = box12112_22_gram846_run0 :=
  box12112_22_gram846_run0_eq

private def box12112_22_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram846_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram846_left : Option (Grid 12) := box12112_22_gram846_leftRows.map Grid.ofRows
private theorem box12112_22_gram846_left_eq : splitChild? row12112Orientation.signs box12112_22_gram846_run0 0 0 2 3 (81699810185230) false = box12112_22_gram846_left := by decide +kernel

private def box12112_22_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram846_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram846_right : Option (Grid 12) := box12112_22_gram846_rightRows.map Grid.ofRows
private theorem box12112_22_gram846_right_eq : splitChild? row12112Orientation.signs box12112_22_gram846_run0 0 0 2 3 (81699810185230) true = box12112_22_gram846_right := by decide +kernel

private def box12112_22_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram846_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130))).map Grid.toRows)
private def box12112_22_gram847_run0 : Option (Grid 12) := box12112_22_gram847_run0Rows.map Grid.ofRows
private theorem box12112_22_gram847_run0_eq : (box12112_22_gram846_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130)) = box12112_22_gram847_run0 := by decide +kernel

private theorem box12112_22_gram847_run : box12112_22_gram846_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563518291626532b132813261322130) = box12112_22_gram847_run0 :=
  box12112_22_gram847_run0_eq

def box12112_22_gram847 : Tree 12 := .close 10 0xb1a5a194b563518291626532b132813261322130
private theorem box12112_22_gram847_checked : box12112_22_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram846_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram847_run (by decide +kernel)

private def box12112_22_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram846_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563b26351829162813261322130))).map Grid.toRows)
private def box12112_22_gram848_run0 : Option (Grid 12) := box12112_22_gram848_run0Rows.map Grid.ofRows
private theorem box12112_22_gram848_run0_eq : (box12112_22_gram846_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563b26351829162813261322130)) = box12112_22_gram848_run0 := by decide +kernel

private theorem box12112_22_gram848_run : box12112_22_gram846_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563b26351829162813261322130) = box12112_22_gram848_run0 :=
  box12112_22_gram848_run0_eq

def box12112_22_gram848 : Tree 12 := .close 11 0x21b7b1a5a1947183b563b26351829162813261322130
private theorem box12112_22_gram848_checked : box12112_22_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram846_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram848_run (by decide +kernel)

def box12112_22_gram846 : Tree 12 := .split 12 0xb372b263b372b26372837263768386528152653251325382 2 3 (81699810185230) box12112_22_gram847 box12112_22_gram848
private theorem box12112_22_gram846_checked : box12112_22_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram842_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram846_run box12112_22_gram846_left_eq box12112_22_gram846_right_eq box12112_22_gram847_checked box12112_22_gram848_checked

def box12112_22_gram842 : Tree 12 := .split 0 0x0 2 8 (-105357406632723) box12112_22_gram843 box12112_22_gram846
private theorem box12112_22_gram842_checked : box12112_22_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram841_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram842_run box12112_22_gram842_left_eq box12112_22_gram842_right_eq box12112_22_gram843_checked box12112_22_gram846_checked

private def box12112_22_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram841_right.bind (run row12112Orientation.signs 6 0x7263a1947683b26391626132))).map Grid.toRows)
private def box12112_22_gram849_run0 : Option (Grid 12) := box12112_22_gram849_run0Rows.map Grid.ofRows
private theorem box12112_22_gram849_run0_eq : (box12112_22_gram841_right.bind (run row12112Orientation.signs 6 0x7263a1947683b26391626132)) = box12112_22_gram849_run0 := by decide +kernel

private theorem box12112_22_gram849_run : box12112_22_gram841_right.bind (run row12112Orientation.signs 6 0x7263a1947683b26391626132) = box12112_22_gram849_run0 :=
  box12112_22_gram849_run0_eq

private def box12112_22_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram849_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram849_left : Option (Grid 12) := box12112_22_gram849_leftRows.map Grid.ofRows
private theorem box12112_22_gram849_left_eq : splitChild? row12112Orientation.signs box12112_22_gram849_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram849_left := by decide +kernel

private def box12112_22_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram849_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram849_right : Option (Grid 12) := box12112_22_gram849_rightRows.map Grid.ofRows
private theorem box12112_22_gram849_right_eq : splitChild? row12112Orientation.signs box12112_22_gram849_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram849_right := by decide +kernel

private def box12112_22_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram849_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_22_gram850_run0 : Option (Grid 12) := box12112_22_gram850_run0Rows.map Grid.ofRows
private theorem box12112_22_gram850_run0_eq : (box12112_22_gram849_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_22_gram850_run0 := by decide +kernel

private theorem box12112_22_gram850_run : box12112_22_gram849_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_22_gram850_run0 :=
  box12112_22_gram850_run0_eq

private def box12112_22_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram850_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram850_left : Option (Grid 12) := box12112_22_gram850_leftRows.map Grid.ofRows
private theorem box12112_22_gram850_left_eq : splitChild? row12112Orientation.signs box12112_22_gram850_run0 0 0 2 3 (81699810185230) false = box12112_22_gram850_left := by decide +kernel

private def box12112_22_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram850_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram850_right : Option (Grid 12) := box12112_22_gram850_rightRows.map Grid.ofRows
private theorem box12112_22_gram850_right_eq : splitChild? row12112Orientation.signs box12112_22_gram850_run0 0 0 2 3 (81699810185230) true = box12112_22_gram850_right := by decide +kernel

private def box12112_22_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram850_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b37265327132513272835382916261322130))).map Grid.toRows)
private def box12112_22_gram851_run0 : Option (Grid 12) := box12112_22_gram851_run0Rows.map Grid.ofRows
private theorem box12112_22_gram851_run0_eq : (box12112_22_gram850_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b37265327132513272835382916261322130)) = box12112_22_gram851_run0 := by decide +kernel

private theorem box12112_22_gram851_run : box12112_22_gram850_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b37265327132513272835382916261322130) = box12112_22_gram851_run0 :=
  box12112_22_gram851_run0_eq

def box12112_22_gram851 : Tree 12 := .close 14 0x21b7b1a5a194b563b263b37265327132513272835382916261322130
private theorem box12112_22_gram851_checked : box12112_22_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram850_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram851_run (by decide +kernel)

private def box12112_22_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram850_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130))).map Grid.toRows)
private def box12112_22_gram852_run0 : Option (Grid 12) := box12112_22_gram852_run0Rows.map Grid.ofRows
private theorem box12112_22_gram852_run0_eq : (box12112_22_gram850_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130)) = box12112_22_gram852_run0 := by decide +kernel

private theorem box12112_22_gram852_run : box12112_22_gram850_right.bind (run row12112Orientation.signs 14 0x61946430406340314321439142514210936291626132513260322130) = box12112_22_gram852_run0 :=
  box12112_22_gram852_run0_eq

def box12112_22_gram852 : Tree 12 := .close 14 0x61946430406340314321439142514210936291626132513260322130
private theorem box12112_22_gram852_checked : box12112_22_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram850_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram852_run (by decide +kernel)

def box12112_22_gram850 : Tree 12 := .split 3 0x728575217283 2 3 (81699810185230) box12112_22_gram851 box12112_22_gram852
private theorem box12112_22_gram850_checked : box12112_22_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram849_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram850_run box12112_22_gram850_left_eq box12112_22_gram850_right_eq box12112_22_gram851_checked box12112_22_gram852_checked

private def box12112_22_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram849_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b26365825182b372863281327132728386528152653251327285758375635382))).map Grid.toRows)
private def box12112_22_gram853_run0 : Option (Grid 12) := box12112_22_gram853_run0Rows.map Grid.ofRows
private theorem box12112_22_gram853_run0_eq : (box12112_22_gram849_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b26365825182b372863281327132728386528152653251327285758375635382)) = box12112_22_gram853_run0 := by decide +kernel

private def box12112_22_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram853_run0.bind (run row12112Orientation.signs 3 0x51a4a1b2a152))).map Grid.toRows)
private def box12112_22_gram853_run32 : Option (Grid 12) := box12112_22_gram853_run32Rows.map Grid.ofRows
private theorem box12112_22_gram853_run32_eq : (box12112_22_gram853_run0.bind (run row12112Orientation.signs 3 0x51a4a1b2a152)) = box12112_22_gram853_run32 := by decide +kernel

private theorem box12112_22_gram853_run : box12112_22_gram849_right.bind (run row12112Orientation.signs 35 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b26365825182b372863281327132728386528152653251327285758375635382) = box12112_22_gram853_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b26365825182b372863281327132728386528152653251327285758375635382 box12112_22_gram853_run0_eq (box12112_22_gram853_run32_eq)

def box12112_22_gram853 : Tree 12 := .close 35 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b26365825182b372863281327132728386528152653251327285758375635382
private theorem box12112_22_gram853_checked : box12112_22_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram849_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram853_run (by decide +kernel)

def box12112_22_gram849 : Tree 12 := .split 6 0x7263a1947683b26391626132 2 8 (-105357406632723) box12112_22_gram850 box12112_22_gram853
private theorem box12112_22_gram849_checked : box12112_22_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram841_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram849_run box12112_22_gram849_left_eq box12112_22_gram849_right_eq box12112_22_gram850_checked box12112_22_gram853_checked

def box12112_22_gram841 : Tree 12 := .split 9 0x9163936292717283b1626132513272302130 3 6 (53975386756422) box12112_22_gram842 box12112_22_gram849
private theorem box12112_22_gram841_checked : box12112_22_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram837_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram841_run box12112_22_gram841_left_eq box12112_22_gram841_right_eq box12112_22_gram842_checked box12112_22_gram849_checked

def box12112_22_gram837 : Tree 12 := .split 0 0x0 2 3 (73670690216640) box12112_22_gram838 box12112_22_gram841
private theorem box12112_22_gram837_checked : box12112_22_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram836_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram837_run box12112_22_gram837_left_eq box12112_22_gram837_right_eq box12112_22_gram838_checked box12112_22_gram841_checked

private def box12112_22_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram836_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_22_gram854_run0 : Option (Grid 12) := box12112_22_gram854_run0Rows.map Grid.ofRows
private theorem box12112_22_gram854_run0_eq : (box12112_22_gram836_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_22_gram854_run0 := by decide +kernel

private theorem box12112_22_gram854_run : box12112_22_gram836_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_22_gram854_run0 :=
  box12112_22_gram854_run0_eq

private def box12112_22_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram854_run0 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram854_left : Option (Grid 12) := box12112_22_gram854_leftRows.map Grid.ofRows
private theorem box12112_22_gram854_left_eq : splitChild? row12112Orientation.signs box12112_22_gram854_run0 0 0 2 3 (73670690216640) false = box12112_22_gram854_left := by decide +kernel

private def box12112_22_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram854_run0 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram854_right : Option (Grid 12) := box12112_22_gram854_rightRows.map Grid.ofRows
private theorem box12112_22_gram854_right_eq : splitChild? row12112Orientation.signs box12112_22_gram854_run0 0 0 2 3 (73670690216640) true = box12112_22_gram854_right := by decide +kernel

private def box12112_22_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram854_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_22_gram855_run0 : Option (Grid 12) := box12112_22_gram855_run0Rows.map Grid.ofRows
private theorem box12112_22_gram855_run0_eq : (box12112_22_gram854_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_22_gram855_run0 := by decide +kernel

private theorem box12112_22_gram855_run : box12112_22_gram854_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_22_gram855_run0 :=
  box12112_22_gram855_run0_eq

def box12112_22_gram855 : Tree 12 := .close 1 0x8632
private theorem box12112_22_gram855_checked : box12112_22_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram854_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram855_run (by decide +kernel)

private def box12112_22_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram854_right.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130))).map Grid.toRows)
private def box12112_22_gram856_run0 : Option (Grid 12) := box12112_22_gram856_run0Rows.map Grid.ofRows
private theorem box12112_22_gram856_run0_eq : (box12112_22_gram854_right.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130)) = box12112_22_gram856_run0 := by decide +kernel

private theorem box12112_22_gram856_run : box12112_22_gram854_right.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130) = box12112_22_gram856_run0 :=
  box12112_22_gram856_run0_eq

def box12112_22_gram856 : Tree 12 := .close 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130
private theorem box12112_22_gram856_checked : box12112_22_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram854_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram856_run (by decide +kernel)

def box12112_22_gram854 : Tree 12 := .split 2 0x42858652 2 3 (73670690216640) box12112_22_gram855 box12112_22_gram856
private theorem box12112_22_gram854_checked : box12112_22_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram836_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram854_run box12112_22_gram854_left_eq box12112_22_gram854_right_eq box12112_22_gram855_checked box12112_22_gram856_checked

def box12112_22_gram836 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-93948630028777) box12112_22_gram837 box12112_22_gram854
private theorem box12112_22_gram836_checked : box12112_22_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram806_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram836_run box12112_22_gram836_left_eq box12112_22_gram836_right_eq box12112_22_gram837_checked box12112_22_gram854_checked

def box12112_22_gram806 : Tree 12 := .split 0 0x0 3 6 (42124539886282) box12112_22_gram807 box12112_22_gram836
private theorem box12112_22_gram806_checked : box12112_22_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram802_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram806_run box12112_22_gram806_left_eq box12112_22_gram806_right_eq box12112_22_gram807_checked box12112_22_gram836_checked

def box12112_22_gram802 : Tree 12 := .split 0 0x0 2 3 (57612450279459) box12112_22_gram803 box12112_22_gram806
private theorem box12112_22_gram802_checked : box12112_22_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram801_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram802_run box12112_22_gram802_left_eq box12112_22_gram802_right_eq box12112_22_gram803_checked box12112_22_gram806_checked

private def box12112_22_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram801_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_22_gram857_run0 : Option (Grid 12) := box12112_22_gram857_run0Rows.map Grid.ofRows
private theorem box12112_22_gram857_run0_eq : (box12112_22_gram801_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_22_gram857_run0 := by decide +kernel

private theorem box12112_22_gram857_run : box12112_22_gram801_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_22_gram857_run0 :=
  box12112_22_gram857_run0_eq

private def box12112_22_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram857_run0 0 0 2 3 (57612450279459) false).map Grid.toRows)
private def box12112_22_gram857_left : Option (Grid 12) := box12112_22_gram857_leftRows.map Grid.ofRows
private theorem box12112_22_gram857_left_eq : splitChild? row12112Orientation.signs box12112_22_gram857_run0 0 0 2 3 (57612450279459) false = box12112_22_gram857_left := by decide +kernel

private def box12112_22_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram857_run0 0 0 2 3 (57612450279459) true).map Grid.toRows)
private def box12112_22_gram857_right : Option (Grid 12) := box12112_22_gram857_rightRows.map Grid.ofRows
private theorem box12112_22_gram857_right_eq : splitChild? row12112Orientation.signs box12112_22_gram857_run0 0 0 2 3 (57612450279459) true = box12112_22_gram857_right := by decide +kernel

private def box12112_22_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram857_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_22_gram858_run0 : Option (Grid 12) := box12112_22_gram858_run0Rows.map Grid.ofRows
private theorem box12112_22_gram858_run0_eq : (box12112_22_gram857_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_22_gram858_run0 := by decide +kernel

private theorem box12112_22_gram858_run : box12112_22_gram857_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_22_gram858_run0 :=
  box12112_22_gram858_run0_eq

def box12112_22_gram858 : Tree 12 := .close 1 0x6532
private theorem box12112_22_gram858_checked : box12112_22_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram857_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram858_run (by decide +kernel)

private def box12112_22_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram857_right.bind (run row12112Orientation.signs 8 0x21636382618286528632653281322130))).map Grid.toRows)
private def box12112_22_gram859_run0 : Option (Grid 12) := box12112_22_gram859_run0Rows.map Grid.ofRows
private theorem box12112_22_gram859_run0_eq : (box12112_22_gram857_right.bind (run row12112Orientation.signs 8 0x21636382618286528632653281322130)) = box12112_22_gram859_run0 := by decide +kernel

private theorem box12112_22_gram859_run : box12112_22_gram857_right.bind (run row12112Orientation.signs 8 0x21636382618286528632653281322130) = box12112_22_gram859_run0 :=
  box12112_22_gram859_run0_eq

def box12112_22_gram859 : Tree 12 := .close 8 0x21636382618286528632653281322130
private theorem box12112_22_gram859_checked : box12112_22_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram857_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram859_run (by decide +kernel)

def box12112_22_gram857 : Tree 12 := .split 2 0x65828632 2 3 (57612450279459) box12112_22_gram858 box12112_22_gram859
private theorem box12112_22_gram857_checked : box12112_22_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram801_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram857_run box12112_22_gram857_left_eq box12112_22_gram857_right_eq box12112_22_gram858_checked box12112_22_gram859_checked

def box12112_22_gram801 : Tree 12 := .split 2 0x61306032 2 8 (-71131076820884) box12112_22_gram802 box12112_22_gram857
theorem box12112_22_gram801_checked : box12112_22_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram801_run box12112_22_gram801_left_eq box12112_22_gram801_right_eq box12112_22_gram802_checked box12112_22_gram857_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

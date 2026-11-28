module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram804_run : box12112_31_gram803_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram803_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram803_left

private def box12112_31_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram803_left 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram804_left : Option (Grid 12) := box12112_31_gram804_leftRows.map Grid.ofRows
private theorem box12112_31_gram804_left_eq : splitChild? row12112Orientation.signs box12112_31_gram803_left 0 0 2 3 (42237112476109) false = box12112_31_gram804_left := by decide +kernel

private def box12112_31_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram803_left 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram804_right : Option (Grid 12) := box12112_31_gram804_rightRows.map Grid.ofRows
private theorem box12112_31_gram804_right_eq : splitChild? row12112Orientation.signs box12112_31_gram803_left 0 0 2 3 (42237112476109) true = box12112_31_gram804_right := by decide +kernel

private def box12112_31_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram804_left.bind (run row12112Orientation.signs 2 0xb1737283))).map Grid.toRows)
private def box12112_31_gram805_run0 : Option (Grid 12) := box12112_31_gram805_run0Rows.map Grid.ofRows
private theorem box12112_31_gram805_run0_eq : (box12112_31_gram804_left.bind (run row12112Orientation.signs 2 0xb1737283)) = box12112_31_gram805_run0 := by decide +kernel

private theorem box12112_31_gram805_run : box12112_31_gram804_left.bind (run row12112Orientation.signs 2 0xb1737283) = box12112_31_gram805_run0 :=
  box12112_31_gram805_run0_eq

private def box12112_31_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram805_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram805_left : Option (Grid 12) := box12112_31_gram805_leftRows.map Grid.ofRows
private theorem box12112_31_gram805_left_eq : splitChild? row12112Orientation.signs box12112_31_gram805_run0 0 0 3 6 (57385793225457) false = box12112_31_gram805_left := by decide +kernel

private def box12112_31_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram805_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram805_right : Option (Grid 12) := box12112_31_gram805_rightRows.map Grid.ofRows
private theorem box12112_31_gram805_right_eq : splitChild? row12112Orientation.signs box12112_31_gram805_run0 0 0 3 6 (57385793225457) true = box12112_31_gram805_right := by decide +kernel

private theorem box12112_31_gram806_run : box12112_31_gram805_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram805_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram805_left

private def box12112_31_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram805_left 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram806_left : Option (Grid 12) := box12112_31_gram806_leftRows.map Grid.ofRows
private theorem box12112_31_gram806_left_eq : splitChild? row12112Orientation.signs box12112_31_gram805_left 0 0 2 8 (-153676122173987) false = box12112_31_gram806_left := by decide +kernel

private def box12112_31_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram805_left 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram806_right : Option (Grid 12) := box12112_31_gram806_rightRows.map Grid.ofRows
private theorem box12112_31_gram806_right_eq : splitChild? row12112Orientation.signs box12112_31_gram805_left 0 0 2 8 (-153676122173987) true = box12112_31_gram806_right := by decide +kernel

private def box12112_31_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram806_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b3727532b263a285728572835082))).map Grid.toRows)
private def box12112_31_gram807_run0 : Option (Grid 12) := box12112_31_gram807_run0Rows.map Grid.ofRows
private theorem box12112_31_gram807_run0_eq : (box12112_31_gram806_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b3727532b263a285728572835082)) = box12112_31_gram807_run0 := by decide +kernel

private theorem box12112_31_gram807_run : box12112_31_gram806_left.bind (run row12112Orientation.signs 11 0xb263b3727285b263b3727532b263a285728572835082) = box12112_31_gram807_run0 :=
  box12112_31_gram807_run0_eq

private def box12112_31_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram807_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram807_left : Option (Grid 12) := box12112_31_gram807_leftRows.map Grid.ofRows
private theorem box12112_31_gram807_left_eq : splitChild? row12112Orientation.signs box12112_31_gram807_run0 0 0 2 3 (36331608302049) false = box12112_31_gram807_left := by decide +kernel

private def box12112_31_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram807_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram807_right : Option (Grid 12) := box12112_31_gram807_rightRows.map Grid.ofRows
private theorem box12112_31_gram807_right_eq : splitChild? row12112Orientation.signs box12112_31_gram807_run0 0 0 2 3 (36331608302049) true = box12112_31_gram807_right := by decide +kernel

private def box12112_31_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram807_left.bind (run row12112Orientation.signs 19 0x4310b3727285b263b37275324051421054967283b26351635382b37265326132513250322130))).map Grid.toRows)
private def box12112_31_gram808_run0 : Option (Grid 12) := box12112_31_gram808_run0Rows.map Grid.ofRows
private theorem box12112_31_gram808_run0_eq : (box12112_31_gram807_left.bind (run row12112Orientation.signs 19 0x4310b3727285b263b37275324051421054967283b26351635382b37265326132513250322130)) = box12112_31_gram808_run0 := by decide +kernel

private theorem box12112_31_gram808_run : box12112_31_gram807_left.bind (run row12112Orientation.signs 19 0x4310b3727285b263b37275324051421054967283b26351635382b37265326132513250322130) = box12112_31_gram808_run0 :=
  box12112_31_gram808_run0_eq

private def box12112_31_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram808_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram808_left : Option (Grid 12) := box12112_31_gram808_leftRows.map Grid.ofRows
private theorem box12112_31_gram808_left_eq : splitChild? row12112Orientation.signs box12112_31_gram808_run0 0 0 3 6 (51527598439919) false = box12112_31_gram808_left := by decide +kernel

private def box12112_31_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram808_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram808_right : Option (Grid 12) := box12112_31_gram808_rightRows.map Grid.ofRows
private theorem box12112_31_gram808_right_eq : splitChild? row12112Orientation.signs box12112_31_gram808_run0 0 0 3 6 (51527598439919) true = box12112_31_gram808_right := by decide +kernel

private def box12112_31_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram808_left.bind (run row12112Orientation.signs 27 0x543151bab1a4a15443b24231431054ba43b2b372b432b1324051431054bab4324251405154bab432425154bab563b263516365326132))).map Grid.toRows)
private def box12112_31_gram809_run0 : Option (Grid 12) := box12112_31_gram809_run0Rows.map Grid.ofRows
private theorem box12112_31_gram809_run0_eq : (box12112_31_gram808_left.bind (run row12112Orientation.signs 27 0x543151bab1a4a15443b24231431054ba43b2b372b432b1324051431054bab4324251405154bab432425154bab563b263516365326132)) = box12112_31_gram809_run0 := by decide +kernel

private theorem box12112_31_gram809_run : box12112_31_gram808_left.bind (run row12112Orientation.signs 27 0x543151bab1a4a15443b24231431054ba43b2b372b432b1324051431054bab4324251405154bab432425154bab563b263516365326132) = box12112_31_gram809_run0 :=
  box12112_31_gram809_run0_eq

def box12112_31_gram809 : Tree 12 := .close 27 0x543151bab1a4a15443b24231431054ba43b2b372b432b1324051431054bab4324251405154bab432425154bab563b263516365326132
private theorem box12112_31_gram809_checked : box12112_31_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram808_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram809_run (by decide +kernel)

private def box12112_31_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram808_right.bind (run row12112Orientation.signs 31 0x51bab1a4b432b132a1324310a3b8a3b5b873b563b263b372b3624251405154baa3b6a152a632b432425154baa2b8a3b6a8b5b873b563b2635163b3626532))).map Grid.toRows)
private def box12112_31_gram810_run0 : Option (Grid 12) := box12112_31_gram810_run0Rows.map Grid.ofRows
private theorem box12112_31_gram810_run0_eq : (box12112_31_gram808_right.bind (run row12112Orientation.signs 31 0x51bab1a4b432b132a1324310a3b8a3b5b873b563b263b372b3624251405154baa3b6a152a632b432425154baa2b8a3b6a8b5b873b563b2635163b3626532)) = box12112_31_gram810_run0 := by decide +kernel

private theorem box12112_31_gram810_run : box12112_31_gram808_right.bind (run row12112Orientation.signs 31 0x51bab1a4b432b132a1324310a3b8a3b5b873b563b263b372b3624251405154baa3b6a152a632b432425154baa2b8a3b6a8b5b873b563b2635163b3626532) = box12112_31_gram810_run0 :=
  box12112_31_gram810_run0_eq

def box12112_31_gram810 : Tree 12 := .close 31 0x51bab1a4b432b132a1324310a3b8a3b5b873b563b263b372b3624251405154baa3b6a152a632b432425154baa2b8a3b6a8b5b873b563b2635163b3626532
private theorem box12112_31_gram810_checked : box12112_31_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram808_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram810_run (by decide +kernel)

def box12112_31_gram808 : Tree 12 := .split 19 0x4310b3727285b263b37275324051421054967283b26351635382b37265326132513250322130 3 6 (51527598439919) box12112_31_gram809 box12112_31_gram810
private theorem box12112_31_gram808_checked : box12112_31_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram807_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram808_run box12112_31_gram808_left_eq box12112_31_gram808_right_eq box12112_31_gram809_checked box12112_31_gram810_checked

private def box12112_31_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram807_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496b263b372917271326451405154967285b263b37275326532648164515120421054967285758372838673b2635382b37281528632763265328132613251322130))).map Grid.toRows)
private def box12112_31_gram811_run0 : Option (Grid 12) := box12112_31_gram811_run0Rows.map Grid.ofRows
private theorem box12112_31_gram811_run0_eq : (box12112_31_gram807_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496b263b372917271326451405154967285b263b37275326532648164515120421054967285758372838673b2635382b37281528632763265328132613251322130)) = box12112_31_gram811_run0 := by decide +kernel

private def box12112_31_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram811_run0.bind (run row12112Orientation.signs 22 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496))).map Grid.toRows)
private def box12112_31_gram811_run32 : Option (Grid 12) := box12112_31_gram811_run32Rows.map Grid.ofRows
private theorem box12112_31_gram811_run32_eq : (box12112_31_gram811_run0.bind (run row12112Orientation.signs 22 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496)) = box12112_31_gram811_run32 := by decide +kernel

private theorem box12112_31_gram811_run : box12112_31_gram807_right.bind (run row12112Orientation.signs 54 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496b263b372917271326451405154967285b263b37275326532648164515120421054967285758372838673b2635382b37281528632763265328132613251322130) = box12112_31_gram811_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496b263b372917271326451405154967285b263b37275326532648164515120421054967285758372838673b2635382b37281528632763265328132613251322130 box12112_31_gram811_run0_eq (box12112_31_gram811_run32_eq)

def box12112_31_gram811 : Tree 12 := .close 54 0xb1a4a152b432b1324321a2b84296a8b5b263b372b832b532645154bab563b263b372b4329271425143105496b263b372917271326451405154967285b263b37275326532648164515120421054967285758372838673b2635382b37281528632763265328132613251322130
private theorem box12112_31_gram811_checked : box12112_31_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram807_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram811_run (by decide +kernel)

def box12112_31_gram807 : Tree 12 := .split 11 0xb263b3727285b263b3727532b263a285728572835082 2 3 (36331608302049) box12112_31_gram808 box12112_31_gram811
private theorem box12112_31_gram807_checked : box12112_31_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram806_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram807_run box12112_31_gram807_left_eq box12112_31_gram807_right_eq box12112_31_gram808_checked box12112_31_gram811_checked

private def box12112_31_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram806_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263753272855082))).map Grid.toRows)
private def box12112_31_gram812_run0 : Option (Grid 12) := box12112_31_gram812_run0Rows.map Grid.ofRows
private theorem box12112_31_gram812_run0_eq : (box12112_31_gram806_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263753272855082)) = box12112_31_gram812_run0 := by decide +kernel

private theorem box12112_31_gram812_run : box12112_31_gram806_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263753272855082) = box12112_31_gram812_run0 :=
  box12112_31_gram812_run0_eq

private def box12112_31_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram812_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram812_left : Option (Grid 12) := box12112_31_gram812_leftRows.map Grid.ofRows
private theorem box12112_31_gram812_left_eq : splitChild? row12112Orientation.signs box12112_31_gram812_run0 0 0 2 3 (36331608302049) false = box12112_31_gram812_left := by decide +kernel

private def box12112_31_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram812_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram812_right : Option (Grid 12) := box12112_31_gram812_rightRows.map Grid.ofRows
private theorem box12112_31_gram812_right_eq : splitChild? row12112Orientation.signs box12112_31_gram812_run0 0 0 2 3 (36331608302049) true = box12112_31_gram812_right := by decide +kernel

private def box12112_31_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram812_left.bind (run row12112Orientation.signs 23 0x51baa1b8a186a8b5b863a6b2b372b832b532b1328132b2638163b372863251327283b26353828652653261322130))).map Grid.toRows)
private def box12112_31_gram813_run0 : Option (Grid 12) := box12112_31_gram813_run0Rows.map Grid.ofRows
private theorem box12112_31_gram813_run0_eq : (box12112_31_gram812_left.bind (run row12112Orientation.signs 23 0x51baa1b8a186a8b5b863a6b2b372b832b532b1328132b2638163b372863251327283b26353828652653261322130)) = box12112_31_gram813_run0 := by decide +kernel

private theorem box12112_31_gram813_run : box12112_31_gram812_left.bind (run row12112Orientation.signs 23 0x51baa1b8a186a8b5b863a6b2b372b832b532b1328132b2638163b372863251327283b26353828652653261322130) = box12112_31_gram813_run0 :=
  box12112_31_gram813_run0_eq

def box12112_31_gram813 : Tree 12 := .close 23 0x51baa1b8a186a8b5b863a6b2b372b832b532b1328132b2638163b372863251327283b26353828652653261322130
private theorem box12112_31_gram813_checked : box12112_31_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram812_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram813_run (by decide +kernel)

private def box12112_31_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram812_right.bind (run row12112Orientation.signs 21 0xa3b6a6b2b372b832b032a285b263b372b263b372a0b672838673b263b063a63276325132803260322130))).map Grid.toRows)
private def box12112_31_gram814_run0 : Option (Grid 12) := box12112_31_gram814_run0Rows.map Grid.ofRows
private theorem box12112_31_gram814_run0_eq : (box12112_31_gram812_right.bind (run row12112Orientation.signs 21 0xa3b6a6b2b372b832b032a285b263b372b263b372a0b672838673b263b063a63276325132803260322130)) = box12112_31_gram814_run0 := by decide +kernel

private theorem box12112_31_gram814_run : box12112_31_gram812_right.bind (run row12112Orientation.signs 21 0xa3b6a6b2b372b832b032a285b263b372b263b372a0b672838673b263b063a63276325132803260322130) = box12112_31_gram814_run0 :=
  box12112_31_gram814_run0_eq

private def box12112_31_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram814_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram814_left : Option (Grid 12) := box12112_31_gram814_leftRows.map Grid.ofRows
private theorem box12112_31_gram814_left_eq : splitChild? row12112Orientation.signs box12112_31_gram814_run0 0 0 3 6 (51527598439919) false = box12112_31_gram814_left := by decide +kernel

private def box12112_31_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram814_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram814_right : Option (Grid 12) := box12112_31_gram814_rightRows.map Grid.ofRows
private theorem box12112_31_gram814_right_eq : splitChild? row12112Orientation.signs box12112_31_gram814_run0 0 0 3 6 (51527598439919) true = box12112_31_gram814_right := by decide +kernel

private def box12112_31_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram814_left.bind (run row12112Orientation.signs 18 0xb132a132a253a3b5b5638163b372a150a0b8a8b5a3658673b563b2635063806265326132))).map Grid.toRows)
private def box12112_31_gram815_run0 : Option (Grid 12) := box12112_31_gram815_run0Rows.map Grid.ofRows
private theorem box12112_31_gram815_run0_eq : (box12112_31_gram814_left.bind (run row12112Orientation.signs 18 0xb132a132a253a3b5b5638163b372a150a0b8a8b5a3658673b563b2635063806265326132)) = box12112_31_gram815_run0 := by decide +kernel

private theorem box12112_31_gram815_run : box12112_31_gram814_left.bind (run row12112Orientation.signs 18 0xb132a132a253a3b5b5638163b372a150a0b8a8b5a3658673b563b2635063806265326132) = box12112_31_gram815_run0 :=
  box12112_31_gram815_run0_eq

private def box12112_31_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram815_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram815_left : Option (Grid 12) := box12112_31_gram815_leftRows.map Grid.ofRows
private theorem box12112_31_gram815_left_eq : splitChild? row12112Orientation.signs box12112_31_gram815_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram815_left := by decide +kernel

private def box12112_31_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram815_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram815_right : Option (Grid 12) := box12112_31_gram815_rightRows.map Grid.ofRows
private theorem box12112_31_gram815_right_eq : splitChild? row12112Orientation.signs box12112_31_gram815_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram815_right := by decide +kernel

private def box12112_31_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram815_left.bind (run row12112Orientation.signs 10 0xb1a5a19491839362815251ba9286b1a551635382))).map Grid.toRows)
private def box12112_31_gram816_run0 : Option (Grid 12) := box12112_31_gram816_run0Rows.map Grid.ofRows
private theorem box12112_31_gram816_run0_eq : (box12112_31_gram815_left.bind (run row12112Orientation.signs 10 0xb1a5a19491839362815251ba9286b1a551635382)) = box12112_31_gram816_run0 := by decide +kernel

private theorem box12112_31_gram816_run : box12112_31_gram815_left.bind (run row12112Orientation.signs 10 0xb1a5a19491839362815251ba9286b1a551635382) = box12112_31_gram816_run0 :=
  box12112_31_gram816_run0_eq

def box12112_31_gram816 : Tree 12 := .close 10 0xb1a5a19491839362815251ba9286b1a551635382
private theorem box12112_31_gram816_checked : box12112_31_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram815_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram816_run (by decide +kernel)

private def box12112_31_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram815_right.bind (run row12112Orientation.signs 6 0x51bab1a5b563538251828132))).map Grid.toRows)
private def box12112_31_gram817_run0 : Option (Grid 12) := box12112_31_gram817_run0Rows.map Grid.ofRows
private theorem box12112_31_gram817_run0_eq : (box12112_31_gram815_right.bind (run row12112Orientation.signs 6 0x51bab1a5b563538251828132)) = box12112_31_gram817_run0 := by decide +kernel

private theorem box12112_31_gram817_run : box12112_31_gram815_right.bind (run row12112Orientation.signs 6 0x51bab1a5b563538251828132) = box12112_31_gram817_run0 :=
  box12112_31_gram817_run0_eq

def box12112_31_gram817 : Tree 12 := .close 6 0x51bab1a5b563538251828132
private theorem box12112_31_gram817_checked : box12112_31_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram815_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram817_run (by decide +kernel)

def box12112_31_gram815 : Tree 12 := .split 18 0xb132a132a253a3b5b5638163b372a150a0b8a8b5a3658673b563b2635063806265326132 2 8 (-148073848626442) box12112_31_gram816 box12112_31_gram817
private theorem box12112_31_gram815_checked : box12112_31_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram814_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram815_run box12112_31_gram815_left_eq box12112_31_gram815_right_eq box12112_31_gram816_checked box12112_31_gram817_checked

private def box12112_31_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram814_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183815251bab132a132a3b5b563a253b3729362a150a0b89286a8b5a3b5a365b8738673b563b2635063b36276326532))).map Grid.toRows)
private def box12112_31_gram818_run0 : Option (Grid 12) := box12112_31_gram818_run0Rows.map Grid.ofRows
private theorem box12112_31_gram818_run0_eq : (box12112_31_gram814_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183815251bab132a132a3b5b563a253b3729362a150a0b89286a8b5a3b5a365b8738673b563b2635063b36276326532)) = box12112_31_gram818_run0 := by decide +kernel

private theorem box12112_31_gram818_run : box12112_31_gram814_right.bind (run row12112Orientation.signs 26 0xb1a5a1949183815251bab132a132a3b5b563a253b3729362a150a0b89286a8b5a3b5a365b8738673b563b2635063b36276326532) = box12112_31_gram818_run0 :=
  box12112_31_gram818_run0_eq

def box12112_31_gram818 : Tree 12 := .close 26 0xb1a5a1949183815251bab132a132a3b5b563a253b3729362a150a0b89286a8b5a3b5a365b8738673b563b2635063b36276326532
private theorem box12112_31_gram818_checked : box12112_31_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram814_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram818_run (by decide +kernel)

def box12112_31_gram814 : Tree 12 := .split 21 0xa3b6a6b2b372b832b032a285b263b372b263b372a0b672838673b263b063a63276325132803260322130 3 6 (51527598439919) box12112_31_gram815 box12112_31_gram818
private theorem box12112_31_gram814_checked : box12112_31_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram812_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram814_run box12112_31_gram814_left_eq box12112_31_gram814_right_eq box12112_31_gram815_checked box12112_31_gram818_checked

def box12112_31_gram812 : Tree 12 := .split 8 0xb372b263b3727285b263753272855082 2 3 (36331608302049) box12112_31_gram813 box12112_31_gram814
private theorem box12112_31_gram812_checked : box12112_31_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram806_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram812_run box12112_31_gram812_left_eq box12112_31_gram812_right_eq box12112_31_gram813_checked box12112_31_gram814_checked

def box12112_31_gram806 : Tree 12 := .split 0 0x0 2 8 (-153676122173987) box12112_31_gram807 box12112_31_gram812
private theorem box12112_31_gram806_checked : box12112_31_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram805_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram806_run box12112_31_gram806_left_eq box12112_31_gram806_right_eq box12112_31_gram807_checked box12112_31_gram812_checked

private def box12112_31_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram805_right.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_31_gram819_run0 : Option (Grid 12) := box12112_31_gram819_run0Rows.map Grid.ofRows
private theorem box12112_31_gram819_run0_eq : (box12112_31_gram805_right.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_31_gram819_run0 := by decide +kernel

private theorem box12112_31_gram819_run : box12112_31_gram805_right.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_31_gram819_run0 :=
  box12112_31_gram819_run0_eq

private def box12112_31_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram819_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram819_left : Option (Grid 12) := box12112_31_gram819_leftRows.map Grid.ofRows
private theorem box12112_31_gram819_left_eq : splitChild? row12112Orientation.signs box12112_31_gram819_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram819_left := by decide +kernel

private def box12112_31_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram819_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram819_right : Option (Grid 12) := box12112_31_gram819_rightRows.map Grid.ofRows
private theorem box12112_31_gram819_right_eq : splitChild? row12112Orientation.signs box12112_31_gram819_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram819_right := by decide +kernel

private def box12112_31_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram819_left.bind (run row12112Orientation.signs 15 0xb372a6b2b263b372b36272857563b263b372b263a2857285768350828632))).map Grid.toRows)
private def box12112_31_gram820_run0 : Option (Grid 12) := box12112_31_gram820_run0Rows.map Grid.ofRows
private theorem box12112_31_gram820_run0_eq : (box12112_31_gram819_left.bind (run row12112Orientation.signs 15 0xb372a6b2b263b372b36272857563b263b372b263a2857285768350828632)) = box12112_31_gram820_run0 := by decide +kernel

private theorem box12112_31_gram820_run : box12112_31_gram819_left.bind (run row12112Orientation.signs 15 0xb372a6b2b263b372b36272857563b263b372b263a2857285768350828632) = box12112_31_gram820_run0 :=
  box12112_31_gram820_run0_eq

private def box12112_31_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram820_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram820_left : Option (Grid 12) := box12112_31_gram820_leftRows.map Grid.ofRows
private theorem box12112_31_gram820_left_eq : splitChild? row12112Orientation.signs box12112_31_gram820_run0 0 0 2 3 (36331608302049) false = box12112_31_gram820_left := by decide +kernel

private def box12112_31_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram820_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram820_right : Option (Grid 12) := box12112_31_gram820_rightRows.map Grid.ofRows
private theorem box12112_31_gram820_right_eq : splitChild? row12112Orientation.signs box12112_31_gram820_run0 0 0 2 3 (36331608302049) true = box12112_31_gram820_right := by decide +kernel

private def box12112_31_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram820_left.bind (run row12112Orientation.signs 27 0x325151bab532b132a132a3b8a2b8a3b5b873b563b263b372b362a352b532a2b8a3b6a8b5b873b563b2635382b372b362653251322130))).map Grid.toRows)
private def box12112_31_gram821_run0 : Option (Grid 12) := box12112_31_gram821_run0Rows.map Grid.ofRows
private theorem box12112_31_gram821_run0_eq : (box12112_31_gram820_left.bind (run row12112Orientation.signs 27 0x325151bab532b132a132a3b8a2b8a3b5b873b563b263b372b362a352b532a2b8a3b6a8b5b873b563b2635382b372b362653251322130)) = box12112_31_gram821_run0 := by decide +kernel

private theorem box12112_31_gram821_run : box12112_31_gram820_left.bind (run row12112Orientation.signs 27 0x325151bab532b132a132a3b8a2b8a3b5b873b563b263b372b362a352b532a2b8a3b6a8b5b873b563b2635382b372b362653251322130) = box12112_31_gram821_run0 :=
  box12112_31_gram821_run0_eq

def box12112_31_gram821 : Tree 12 := .close 27 0x325151bab532b132a132a3b8a2b8a3b5b873b563b263b372b362a352b532a2b8a3b6a8b5b873b563b2635382b372b362653251322130
private theorem box12112_31_gram821_checked : box12112_31_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram820_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram821_run (by decide +kernel)

private def box12112_31_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram820_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b37264514251405154bab563b263b372b362b4324251431054967285b263b3727532653264514051512042105496728575837283b2635382b36276326532613251322130))).map Grid.toRows)
private def box12112_31_gram822_run0 : Option (Grid 12) := box12112_31_gram822_run0Rows.map Grid.ofRows
private theorem box12112_31_gram822_run0_eq : (box12112_31_gram820_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b37264514251405154bab563b263b372b362b4324251431054967285b263b3727532653264514051512042105496728575837283b2635382b36276326532613251322130)) = box12112_31_gram822_run0 := by decide +kernel

private def box12112_31_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram822_run0.bind (run row12112Orientation.signs 16 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b3726451))).map Grid.toRows)
private def box12112_31_gram822_run32 : Option (Grid 12) := box12112_31_gram822_run32Rows.map Grid.ofRows
private theorem box12112_31_gram822_run32_eq : (box12112_31_gram822_run0.bind (run row12112Orientation.signs 16 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b3726451)) = box12112_31_gram822_run32 := by decide +kernel

private theorem box12112_31_gram822_run : box12112_31_gram820_right.bind (run row12112Orientation.signs 48 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b37264514251405154bab563b263b372b362b4324251431054967285b263b3727532653264514051512042105496728575837283b2635382b36276326532613251322130) = box12112_31_gram822_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b37264514251405154bab563b263b372b362b4324251431054967285b263b3727532653264514051512042105496728575837283b2635382b36276326532613251322130 box12112_31_gram822_run0_eq (box12112_31_gram822_run32_eq)

def box12112_31_gram822 : Tree 12 := .close 48 0xb1a4a152b432b132423143214310a2b842969286a8b5b873867343b2b37264514251405154bab563b263b372b362b4324251431054967285b263b3727532653264514051512042105496728575837283b2635382b36276326532613251322130
private theorem box12112_31_gram822_checked : box12112_31_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram820_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram822_run (by decide +kernel)

def box12112_31_gram820 : Tree 12 := .split 15 0xb372a6b2b263b372b36272857563b263b372b263a2857285768350828632 2 3 (36331608302049) box12112_31_gram821 box12112_31_gram822
private theorem box12112_31_gram820_checked : box12112_31_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram819_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram820_run box12112_31_gram820_left_eq box12112_31_gram820_right_eq box12112_31_gram821_checked box12112_31_gram822_checked

private def box12112_31_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram819_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b263b372b362b563b263b372b362b263b372b362b263b372b263a2857285))).map Grid.toRows)
private def box12112_31_gram823_run0 : Option (Grid 12) := box12112_31_gram823_run0Rows.map Grid.ofRows
private theorem box12112_31_gram823_run0_eq : (box12112_31_gram819_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b263b372b362b563b263b372b362b263b372b362b263b372b263a2857285)) = box12112_31_gram823_run0 := by decide +kernel

private theorem box12112_31_gram823_run : box12112_31_gram819_right.bind (run row12112Orientation.signs 18 0xa2b8a8b5b873b263b372b362b563b263b372b362b263b372b362b263b372b263a2857285) = box12112_31_gram823_run0 :=
  box12112_31_gram823_run0_eq

private def box12112_31_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram823_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram823_left : Option (Grid 12) := box12112_31_gram823_leftRows.map Grid.ofRows
private theorem box12112_31_gram823_left_eq : splitChild? row12112Orientation.signs box12112_31_gram823_run0 0 0 2 3 (36331608302049) false = box12112_31_gram823_left := by decide +kernel

private def box12112_31_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram823_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram823_right : Option (Grid 12) := box12112_31_gram823_rightRows.map Grid.ofRows
private theorem box12112_31_gram823_right_eq : splitChild? row12112Orientation.signs box12112_31_gram823_run0 0 0 2 3 (36331608302049) true = box12112_31_gram823_right := by decide +kernel

private def box12112_31_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram823_left.bind (run row12112Orientation.signs 7 0xb283b873b263b37272b37283b362))).map Grid.toRows)
private def box12112_31_gram824_run0 : Option (Grid 12) := box12112_31_gram824_run0Rows.map Grid.ofRows
private theorem box12112_31_gram824_run0_eq : (box12112_31_gram823_left.bind (run row12112Orientation.signs 7 0xb283b873b263b37272b37283b362)) = box12112_31_gram824_run0 := by decide +kernel

private theorem box12112_31_gram824_run : box12112_31_gram823_left.bind (run row12112Orientation.signs 7 0xb283b873b263b37272b37283b362) = box12112_31_gram824_run0 :=
  box12112_31_gram824_run0_eq

def box12112_31_gram824 : Tree 12 := .close 7 0xb283b873b263b37272b37283b362
private theorem box12112_31_gram824_checked : box12112_31_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram823_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram824_run (by decide +kernel)

private def box12112_31_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram823_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b36293628152b5326532532151ba92868673a1527632b532b13251322130))).map Grid.toRows)
private def box12112_31_gram825_run0 : Option (Grid 12) := box12112_31_gram825_run0Rows.map Grid.ofRows
private theorem box12112_31_gram825_run0_eq : (box12112_31_gram823_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b36293628152b5326532532151ba92868673a1527632b532b13251322130)) = box12112_31_gram825_run0 := by decide +kernel

private theorem box12112_31_gram825_run : box12112_31_gram823_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183b563b36293628152b5326532532151ba92868673a1527632b532b13251322130) = box12112_31_gram825_run0 :=
  box12112_31_gram825_run0_eq

def box12112_31_gram825 : Tree 12 := .close 19 0xb1a5a1949183b563b36293628152b5326532532151ba92868673a1527632b532b13251322130
private theorem box12112_31_gram825_checked : box12112_31_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram823_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram825_run (by decide +kernel)

def box12112_31_gram823 : Tree 12 := .split 18 0xa2b8a8b5b873b263b372b362b563b263b372b362b263b372b362b263b372b263a2857285 2 3 (36331608302049) box12112_31_gram824 box12112_31_gram825
private theorem box12112_31_gram823_checked : box12112_31_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram819_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram823_run box12112_31_gram823_left_eq box12112_31_gram823_right_eq box12112_31_gram824_checked box12112_31_gram825_checked

def box12112_31_gram819 : Tree 12 := .split 3 0x756376836532 2 8 (-153676122173987) box12112_31_gram820 box12112_31_gram823
private theorem box12112_31_gram819_checked : box12112_31_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram805_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram819_run box12112_31_gram819_left_eq box12112_31_gram819_right_eq box12112_31_gram820_checked box12112_31_gram823_checked

def box12112_31_gram805 : Tree 12 := .split 2 0xb1737283 3 6 (57385793225457) box12112_31_gram806 box12112_31_gram819
private theorem box12112_31_gram805_checked : box12112_31_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram804_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram805_run box12112_31_gram805_left_eq box12112_31_gram805_right_eq box12112_31_gram806_checked box12112_31_gram819_checked

private def box12112_31_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram804_right.bind (run row12112Orientation.signs 16 0x92717285b263b3729172753271327285752172857283b263b162613251322130))).map Grid.toRows)
private def box12112_31_gram826_run0 : Option (Grid 12) := box12112_31_gram826_run0Rows.map Grid.ofRows
private theorem box12112_31_gram826_run0_eq : (box12112_31_gram804_right.bind (run row12112Orientation.signs 16 0x92717285b263b3729172753271327285752172857283b263b162613251322130)) = box12112_31_gram826_run0 := by decide +kernel

private theorem box12112_31_gram826_run : box12112_31_gram804_right.bind (run row12112Orientation.signs 16 0x92717285b263b3729172753271327285752172857283b263b162613251322130) = box12112_31_gram826_run0 :=
  box12112_31_gram826_run0_eq

private def box12112_31_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram826_run0 0 0 3 6 (57385793225457) false).map Grid.toRows)
private def box12112_31_gram826_left : Option (Grid 12) := box12112_31_gram826_leftRows.map Grid.ofRows
private theorem box12112_31_gram826_left_eq : splitChild? row12112Orientation.signs box12112_31_gram826_run0 0 0 3 6 (57385793225457) false = box12112_31_gram826_left := by decide +kernel

private def box12112_31_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram826_run0 0 0 3 6 (57385793225457) true).map Grid.toRows)
private def box12112_31_gram826_right : Option (Grid 12) := box12112_31_gram826_rightRows.map Grid.ofRows
private theorem box12112_31_gram826_right_eq : splitChild? row12112Orientation.signs box12112_31_gram826_run0 0 0 3 6 (57385793225457) true = box12112_31_gram826_right := by decide +kernel

private def box12112_31_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram826_left.bind (run row12112Orientation.signs 21 0xa8b5b563b263b372b263b372b832b263b372b263b063b372a0528673b2635063b3729362763265326032))).map Grid.toRows)
private def box12112_31_gram827_run0 : Option (Grid 12) := box12112_31_gram827_run0Rows.map Grid.ofRows
private theorem box12112_31_gram827_run0_eq : (box12112_31_gram826_left.bind (run row12112Orientation.signs 21 0xa8b5b563b263b372b263b372b832b263b372b263b063b372a0528673b2635063b3729362763265326032)) = box12112_31_gram827_run0 := by decide +kernel

private theorem box12112_31_gram827_run : box12112_31_gram826_left.bind (run row12112Orientation.signs 21 0xa8b5b563b263b372b263b372b832b263b372b263b063b372a0528673b2635063b3729362763265326032) = box12112_31_gram827_run0 :=
  box12112_31_gram827_run0_eq

private def box12112_31_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram827_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram827_left : Option (Grid 12) := box12112_31_gram827_leftRows.map Grid.ofRows
private theorem box12112_31_gram827_left_eq : splitChild? row12112Orientation.signs box12112_31_gram827_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram827_left := by decide +kernel

private def box12112_31_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram827_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram827_right : Option (Grid 12) := box12112_31_gram827_rightRows.map Grid.ofRows
private theorem box12112_31_gram827_right_eq : splitChild? row12112Orientation.signs box12112_31_gram827_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram827_right := by decide +kernel

private def box12112_31_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram827_left.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194a6b39183b563b263a653a253b37293626532b1329271a321a380a150a0b8a8b5a2857285a365a19475837283918371835183b563b263b38253825082b3728062b8328132b032))).map Grid.toRows)
private def box12112_31_gram828_run0 : Option (Grid 12) := box12112_31_gram828_run0Rows.map Grid.ofRows
private theorem box12112_31_gram828_run0_eq : (box12112_31_gram827_left.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194a6b39183b563b263a653a253b37293626532b1329271a321a380a150a0b8a8b5a2857285a365a19475837283918371835183b563b263b38253825082b3728062b8328132b032)) = box12112_31_gram828_run0 := by decide +kernel

private def box12112_31_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram828_run0.bind (run row12112Orientation.signs 7 0x21baa1b6b1a5a194a6b39183b563))).map Grid.toRows)
private def box12112_31_gram828_run32 : Option (Grid 12) := box12112_31_gram828_run32Rows.map Grid.ofRows
private theorem box12112_31_gram828_run32_eq : (box12112_31_gram828_run0.bind (run row12112Orientation.signs 7 0x21baa1b6b1a5a194a6b39183b563)) = box12112_31_gram828_run32 := by decide +kernel

private theorem box12112_31_gram828_run : box12112_31_gram827_left.bind (run row12112Orientation.signs 39 0x21baa1b6b1a5a194a6b39183b563b263a653a253b37293626532b1329271a321a380a150a0b8a8b5a2857285a365a19475837283918371835183b563b263b38253825082b3728062b8328132b032) = box12112_31_gram828_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x21baa1b6b1a5a194a6b39183b563b263a653a253b37293626532b1329271a321a380a150a0b8a8b5a2857285a365a19475837283918371835183b563b263b38253825082b3728062b8328132b032 box12112_31_gram828_run0_eq (box12112_31_gram828_run32_eq)

def box12112_31_gram828 : Tree 12 := .close 39 0x21baa1b6b1a5a194a6b39183b563b263a653a253b37293626532b1329271a321a380a150a0b8a8b5a2857285a365a19475837283918371835183b563b263b38253825082b3728062b8328132b032
private theorem box12112_31_gram828_checked : box12112_31_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram827_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram828_run (by decide +kernel)

private def box12112_31_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram827_right.bind (run row12112Orientation.signs 3 0xb37272855082))).map Grid.toRows)
private def box12112_31_gram829_run0 : Option (Grid 12) := box12112_31_gram829_run0Rows.map Grid.ofRows
private theorem box12112_31_gram829_run0_eq : (box12112_31_gram827_right.bind (run row12112Orientation.signs 3 0xb37272855082)) = box12112_31_gram829_run0 := by decide +kernel

private theorem box12112_31_gram829_run : box12112_31_gram827_right.bind (run row12112Orientation.signs 3 0xb37272855082) = box12112_31_gram829_run0 :=
  box12112_31_gram829_run0_eq

private def box12112_31_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram829_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram829_left : Option (Grid 12) := box12112_31_gram829_leftRows.map Grid.ofRows
private theorem box12112_31_gram829_left_eq : splitChild? row12112Orientation.signs box12112_31_gram829_run0 0 0 2 3 (48142616650169) false = box12112_31_gram829_left := by decide +kernel

private def box12112_31_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram829_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram829_right : Option (Grid 12) := box12112_31_gram829_rightRows.map Grid.ofRows
private theorem box12112_31_gram829_right_eq : splitChild? row12112Orientation.signs box12112_31_gram829_run0 0 0 2 3 (48142616650169) true = box12112_31_gram829_right := by decide +kernel

private def box12112_31_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram829_left.bind (run row12112Orientation.signs 16 0xa285b372b132b032b263b872b37250327283b263b37250626532513292712130))).map Grid.toRows)
private def box12112_31_gram830_run0 : Option (Grid 12) := box12112_31_gram830_run0Rows.map Grid.ofRows
private theorem box12112_31_gram830_run0_eq : (box12112_31_gram829_left.bind (run row12112Orientation.signs 16 0xa285b372b132b032b263b872b37250327283b263b37250626532513292712130)) = box12112_31_gram830_run0 := by decide +kernel

private theorem box12112_31_gram830_run : box12112_31_gram829_left.bind (run row12112Orientation.signs 16 0xa285b372b132b032b263b872b37250327283b263b37250626532513292712130) = box12112_31_gram830_run0 :=
  box12112_31_gram830_run0_eq

private def box12112_31_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram830_run0 0 0 3 6 (51527598439919) false).map Grid.toRows)
private def box12112_31_gram830_left : Option (Grid 12) := box12112_31_gram830_leftRows.map Grid.ofRows
private theorem box12112_31_gram830_left_eq : splitChild? row12112Orientation.signs box12112_31_gram830_run0 0 0 3 6 (51527598439919) false = box12112_31_gram830_left := by decide +kernel

private def box12112_31_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram830_run0 0 0 3 6 (51527598439919) true).map Grid.toRows)
private def box12112_31_gram830_right : Option (Grid 12) := box12112_31_gram830_rightRows.map Grid.ofRows
private theorem box12112_31_gram830_right_eq : splitChild? row12112Orientation.signs box12112_31_gram830_run0 0 0 3 6 (51527598439919) true = box12112_31_gram830_right := by decide +kernel

private def box12112_31_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram830_left.bind (run row12112Orientation.signs 15 0xb2639362b132b0329271b3729783b263b3729362b2639162653261326032))).map Grid.toRows)
private def box12112_31_gram831_run0 : Option (Grid 12) := box12112_31_gram831_run0Rows.map Grid.ofRows
private theorem box12112_31_gram831_run0_eq : (box12112_31_gram830_left.bind (run row12112Orientation.signs 15 0xb2639362b132b0329271b3729783b263b3729362b2639162653261326032)) = box12112_31_gram831_run0 := by decide +kernel

private theorem box12112_31_gram831_run : box12112_31_gram830_left.bind (run row12112Orientation.signs 15 0xb2639362b132b0329271b3729783b263b3729362b2639162653261326032) = box12112_31_gram831_run0 :=
  box12112_31_gram831_run0_eq

private def box12112_31_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram831_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram831_left : Option (Grid 12) := box12112_31_gram831_leftRows.map Grid.ofRows
private theorem box12112_31_gram831_left_eq : splitChild? row12112Orientation.signs box12112_31_gram831_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram831_left := by decide +kernel

private def box12112_31_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram831_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram831_right : Option (Grid 12) := box12112_31_gram831_rightRows.map Grid.ofRows
private theorem box12112_31_gram831_right_eq : splitChild? row12112Orientation.signs box12112_31_gram831_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram831_right := by decide +kernel

private def box12112_31_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram831_left.bind (run row12112Orientation.signs 7 0xb1a5a1949183b563516353828132))).map Grid.toRows)
private def box12112_31_gram832_run0 : Option (Grid 12) := box12112_31_gram832_run0Rows.map Grid.ofRows
private theorem box12112_31_gram832_run0_eq : (box12112_31_gram831_left.bind (run row12112Orientation.signs 7 0xb1a5a1949183b563516353828132)) = box12112_31_gram832_run0 := by decide +kernel

private theorem box12112_31_gram832_run : box12112_31_gram831_left.bind (run row12112Orientation.signs 7 0xb1a5a1949183b563516353828132) = box12112_31_gram832_run0 :=
  box12112_31_gram832_run0_eq

def box12112_31_gram832 : Tree 12 := .close 7 0xb1a5a1949183b563516353828132
private theorem box12112_31_gram832_checked : box12112_31_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram831_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram832_run (by decide +kernel)

private def box12112_31_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram831_right.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b563b3729362a15265325132a2b19271a1505120a0b8a8b5b1a5a19472839183b56353825082b872806286528132))).map Grid.toRows)
private def box12112_31_gram833_run0 : Option (Grid 12) := box12112_31_gram833_run0Rows.map Grid.ofRows
private theorem box12112_31_gram833_run0_eq : (box12112_31_gram831_right.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b563b3729362a15265325132a2b19271a1505120a0b8a8b5b1a5a19472839183b56353825082b872806286528132)) = box12112_31_gram833_run0 := by decide +kernel

private theorem box12112_31_gram833_run : box12112_31_gram831_right.bind (run row12112Orientation.signs 28 0x51baa1b5b1a5a1949183b563b3729362a15265325132a2b19271a1505120a0b8a8b5b1a5a19472839183b56353825082b872806286528132) = box12112_31_gram833_run0 :=
  box12112_31_gram833_run0_eq

def box12112_31_gram833 : Tree 12 := .close 28 0x51baa1b5b1a5a1949183b563b3729362a15265325132a2b19271a1505120a0b8a8b5b1a5a19472839183b56353825082b872806286528132
private theorem box12112_31_gram833_checked : box12112_31_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram831_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram833_run (by decide +kernel)

def box12112_31_gram831 : Tree 12 := .split 15 0xb2639362b132b0329271b3729783b263b3729362b2639162653261326032 2 8 (-148073848626442) box12112_31_gram832 box12112_31_gram833
private theorem box12112_31_gram831_checked : box12112_31_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram830_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram831_run box12112_31_gram831_left_eq box12112_31_gram831_right_eq box12112_31_gram832_checked box12112_31_gram833_checked

private def box12112_31_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram830_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183815251baa152a2b1a150a0b8a8b5b1a5a194b563b26391628062653261326032))).map Grid.toRows)
private def box12112_31_gram834_run0 : Option (Grid 12) := box12112_31_gram834_run0Rows.map Grid.ofRows
private theorem box12112_31_gram834_run0_eq : (box12112_31_gram830_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183815251baa152a2b1a150a0b8a8b5b1a5a194b563b26391628062653261326032)) = box12112_31_gram834_run0 := by decide +kernel

private theorem box12112_31_gram834_run : box12112_31_gram830_right.bind (run row12112Orientation.signs 19 0xb1a5a1949183815251baa152a2b1a150a0b8a8b5b1a5a194b563b26391628062653261326032) = box12112_31_gram834_run0 :=
  box12112_31_gram834_run0_eq

def box12112_31_gram834 : Tree 12 := .close 19 0xb1a5a1949183815251baa152a2b1a150a0b8a8b5b1a5a194b563b26391628062653261326032
private theorem box12112_31_gram834_checked : box12112_31_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram830_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram834_run (by decide +kernel)

def box12112_31_gram830 : Tree 12 := .split 16 0xa285b372b132b032b263b872b37250327283b263b37250626532513292712130 3 6 (51527598439919) box12112_31_gram831 box12112_31_gram834
private theorem box12112_31_gram830_checked : box12112_31_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram829_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram830_run box12112_31_gram830_left_eq box12112_31_gram830_right_eq box12112_31_gram831_checked box12112_31_gram834_checked

private def box12112_31_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram829_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b37293626532b1325132927172839183b2635382813271322130))).map Grid.toRows)
private def box12112_31_gram835_run0 : Option (Grid 12) := box12112_31_gram835_run0Rows.map Grid.ofRows
private theorem box12112_31_gram835_run0_eq : (box12112_31_gram829_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b37293626532b1325132927172839183b2635382813271322130)) = box12112_31_gram835_run0 := by decide +kernel

private theorem box12112_31_gram835_run : box12112_31_gram829_right.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563b37293626532b1325132927172839183b2635382813271322130) = box12112_31_gram835_run0 :=
  box12112_31_gram835_run0_eq

def box12112_31_gram835 : Tree 12 := .close 18 0x51bab1a5a1949183b563b37293626532b1325132927172839183b2635382813271322130
private theorem box12112_31_gram835_checked : box12112_31_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram829_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram835_run (by decide +kernel)

def box12112_31_gram829 : Tree 12 := .split 3 0xb37272855082 2 3 (48142616650169) box12112_31_gram830 box12112_31_gram835
private theorem box12112_31_gram829_checked : box12112_31_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram827_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram829_run box12112_31_gram829_left_eq box12112_31_gram829_right_eq box12112_31_gram830_checked box12112_31_gram835_checked

def box12112_31_gram827 : Tree 12 := .split 21 0xa8b5b563b263b372b263b372b832b263b372b263b063b372a0528673b2635063b3729362763265326032 2 8 (-153676122173987) box12112_31_gram828 box12112_31_gram829
private theorem box12112_31_gram827_checked : box12112_31_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram826_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram827_run box12112_31_gram827_left_eq box12112_31_gram827_right_eq box12112_31_gram828_checked box12112_31_gram829_checked

private def box12112_31_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram826_right.bind (run row12112Orientation.signs 7 0xb263b3728673b263b37276326032))).map Grid.toRows)
private def box12112_31_gram836_run0 : Option (Grid 12) := box12112_31_gram836_run0Rows.map Grid.ofRows
private theorem box12112_31_gram836_run0_eq : (box12112_31_gram826_right.bind (run row12112Orientation.signs 7 0xb263b3728673b263b37276326032)) = box12112_31_gram836_run0 := by decide +kernel

private theorem box12112_31_gram836_run : box12112_31_gram826_right.bind (run row12112Orientation.signs 7 0xb263b3728673b263b37276326032) = box12112_31_gram836_run0 :=
  box12112_31_gram836_run0_eq

private def box12112_31_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram836_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram836_left : Option (Grid 12) := box12112_31_gram836_leftRows.map Grid.ofRows
private theorem box12112_31_gram836_left_eq : splitChild? row12112Orientation.signs box12112_31_gram836_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram836_left := by decide +kernel

private def box12112_31_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram836_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram836_right : Option (Grid 12) := box12112_31_gram836_rightRows.map Grid.ofRows
private theorem box12112_31_gram836_right_eq : splitChild? row12112Orientation.signs box12112_31_gram836_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram836_right := by decide +kernel

private def box12112_31_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram836_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b3729172b8326532b1327132513281309286728575837283b263b3825382b372806286328132))).map Grid.toRows)
private def box12112_31_gram837_run0 : Option (Grid 12) := box12112_31_gram837_run0Rows.map Grid.ofRows
private theorem box12112_31_gram837_run0_eq : (box12112_31_gram836_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b3729172b8326532b1327132513281309286728575837283b263b3825382b372806286328132)) = box12112_31_gram837_run0 := by decide +kernel

private theorem box12112_31_gram837_run : box12112_31_gram836_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b3729172b8326532b1327132513281309286728575837283b263b3825382b372806286328132) = box12112_31_gram837_run0 :=
  box12112_31_gram837_run0_eq

def box12112_31_gram837 : Tree 12 := .close 26 0x51baa1b8a8b5b1a5a194b563b872b3729172b8326532b1327132513281309286728575837283b263b3825382b372806286328132
private theorem box12112_31_gram837_checked : box12112_31_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram836_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram837_run (by decide +kernel)

private def box12112_31_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram836_right.bind (run row12112Orientation.signs 7 0xb263b372b263b063b37272855082))).map Grid.toRows)
private def box12112_31_gram838_run0 : Option (Grid 12) := box12112_31_gram838_run0Rows.map Grid.ofRows
private theorem box12112_31_gram838_run0_eq : (box12112_31_gram836_right.bind (run row12112Orientation.signs 7 0xb263b372b263b063b37272855082)) = box12112_31_gram838_run0 := by decide +kernel

private theorem box12112_31_gram838_run : box12112_31_gram836_right.bind (run row12112Orientation.signs 7 0xb263b372b263b063b37272855082) = box12112_31_gram838_run0 :=
  box12112_31_gram838_run0_eq

private def box12112_31_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram838_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram838_left : Option (Grid 12) := box12112_31_gram838_leftRows.map Grid.ofRows
private theorem box12112_31_gram838_left_eq : splitChild? row12112Orientation.signs box12112_31_gram838_run0 0 0 2 3 (48142616650169) false = box12112_31_gram838_left := by decide +kernel

private def box12112_31_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram838_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram838_right : Option (Grid 12) := box12112_31_gram838_rightRows.map Grid.ofRows
private theorem box12112_31_gram838_right_eq : splitChild? row12112Orientation.signs box12112_31_gram838_run0 0 0 2 3 (48142616650169) true = box12112_31_gram838_right := by decide +kernel

private def box12112_31_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram838_left.bind (run row12112Orientation.signs 28 0xa150a0b8a8b5b873b563b372b362b132b032b263b372b362806250329271a0b68673b2635063b372b362b062a63276326532513260322130))).map Grid.toRows)
private def box12112_31_gram839_run0 : Option (Grid 12) := box12112_31_gram839_run0Rows.map Grid.ofRows
private theorem box12112_31_gram839_run0_eq : (box12112_31_gram838_left.bind (run row12112Orientation.signs 28 0xa150a0b8a8b5b873b563b372b362b132b032b263b372b362806250329271a0b68673b2635063b372b362b062a63276326532513260322130)) = box12112_31_gram839_run0 := by decide +kernel

private theorem box12112_31_gram839_run : box12112_31_gram838_left.bind (run row12112Orientation.signs 28 0xa150a0b8a8b5b873b563b372b362b132b032b263b372b362806250329271a0b68673b2635063b372b362b062a63276326532513260322130) = box12112_31_gram839_run0 :=
  box12112_31_gram839_run0_eq

private def box12112_31_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram839_run0 0 0 3 6 (63243988010995) false).map Grid.toRows)
private def box12112_31_gram839_left : Option (Grid 12) := box12112_31_gram839_leftRows.map Grid.ofRows
private theorem box12112_31_gram839_left_eq : splitChild? row12112Orientation.signs box12112_31_gram839_run0 0 0 3 6 (63243988010995) false = box12112_31_gram839_left := by decide +kernel

private def box12112_31_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram839_run0 0 0 3 6 (63243988010995) true).map Grid.toRows)
private def box12112_31_gram839_right : Option (Grid 12) := box12112_31_gram839_rightRows.map Grid.ofRows
private theorem box12112_31_gram839_right_eq : splitChild? row12112Orientation.signs box12112_31_gram839_run0 0 0 3 6 (63243988010995) true = box12112_31_gram839_right := by decide +kernel

private def box12112_31_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram839_left.bind (run row12112Orientation.signs 13 0x51a4a1b2a152a2b15461a25151bab1a5a194b563916265326132))).map Grid.toRows)
private def box12112_31_gram840_run0 : Option (Grid 12) := box12112_31_gram840_run0Rows.map Grid.ofRows
private theorem box12112_31_gram840_run0_eq : (box12112_31_gram839_left.bind (run row12112Orientation.signs 13 0x51a4a1b2a152a2b15461a25151bab1a5a194b563916265326132)) = box12112_31_gram840_run0 := by decide +kernel

private theorem box12112_31_gram840_run : box12112_31_gram839_left.bind (run row12112Orientation.signs 13 0x51a4a1b2a152a2b15461a25151bab1a5a194b563916265326132) = box12112_31_gram840_run0 :=
  box12112_31_gram840_run0_eq

def box12112_31_gram840 : Tree 12 := .close 13 0x51a4a1b2a152a2b15461a25151bab1a5a194b563916265326132
private theorem box12112_31_gram840_checked : box12112_31_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram839_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram840_run (by decide +kernel)

private def box12112_31_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram839_right.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b873b563b263b362916265326132))).map Grid.toRows)
private def box12112_31_gram841_run0 : Option (Grid 12) := box12112_31_gram841_run0Rows.map Grid.ofRows
private theorem box12112_31_gram841_run0_eq : (box12112_31_gram839_right.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b873b563b263b362916265326132)) = box12112_31_gram841_run0 := by decide +kernel

private theorem box12112_31_gram841_run : box12112_31_gram839_right.bind (run row12112Orientation.signs 18 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b873b563b263b362916265326132) = box12112_31_gram841_run0 :=
  box12112_31_gram841_run0_eq

def box12112_31_gram841 : Tree 12 := .close 18 0xb1a2a152b132a2b1a251a15051baa0b8a8b5b1a5a194b873b563b263b362916265326132
private theorem box12112_31_gram841_checked : box12112_31_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram839_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram841_run (by decide +kernel)

def box12112_31_gram839 : Tree 12 := .split 28 0xa150a0b8a8b5b873b563b372b362b132b032b263b372b362806250329271a0b68673b2635063b372b362b062a63276326532513260322130 3 6 (63243988010995) box12112_31_gram840 box12112_31_gram841
private theorem box12112_31_gram839_checked : box12112_31_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram838_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram839_run box12112_31_gram839_left_eq box12112_31_gram839_right_eq box12112_31_gram840_checked box12112_31_gram841_checked

private def box12112_31_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram838_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a15265325132a2b1b1a5a1947283b563b2635382b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_31_gram842_run0 : Option (Grid 12) := box12112_31_gram842_run0Rows.map Grid.ofRows
private theorem box12112_31_gram842_run0_eq : (box12112_31_gram838_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a15265325132a2b1b1a5a1947283b563b2635382b37291626532b1326132513292712130)) = box12112_31_gram842_run0 := by decide +kernel

private theorem box12112_31_gram842_run : box12112_31_gram838_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a15265325132a2b1b1a5a1947283b563b2635382b37291626532b1326132513292712130) = box12112_31_gram842_run0 :=
  box12112_31_gram842_run0_eq

def box12112_31_gram842 : Tree 12 := .close 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a15265325132a2b1b1a5a1947283b563b2635382b37291626532b1326132513292712130
private theorem box12112_31_gram842_checked : box12112_31_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram838_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram842_run (by decide +kernel)

def box12112_31_gram838 : Tree 12 := .split 7 0xb263b372b263b063b37272855082 2 3 (48142616650169) box12112_31_gram839 box12112_31_gram842
private theorem box12112_31_gram838_checked : box12112_31_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram836_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram838_run box12112_31_gram838_left_eq box12112_31_gram838_right_eq box12112_31_gram839_checked box12112_31_gram842_checked

def box12112_31_gram836 : Tree 12 := .split 7 0xb263b3728673b263b37276326032 2 8 (-153676122173987) box12112_31_gram837 box12112_31_gram838
private theorem box12112_31_gram836_checked : box12112_31_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram826_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram836_run box12112_31_gram836_left_eq box12112_31_gram836_right_eq box12112_31_gram837_checked box12112_31_gram838_checked

def box12112_31_gram826 : Tree 12 := .split 16 0x92717285b263b3729172753271327285752172857283b263b162613251322130 3 6 (57385793225457) box12112_31_gram827 box12112_31_gram836
private theorem box12112_31_gram826_checked : box12112_31_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram804_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram826_run box12112_31_gram826_left_eq box12112_31_gram826_right_eq box12112_31_gram827_checked box12112_31_gram836_checked

def box12112_31_gram804 : Tree 12 := .split 0 0x0 2 3 (42237112476109) box12112_31_gram805 box12112_31_gram826
theorem box12112_31_gram804_checked : box12112_31_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram803_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram804_run box12112_31_gram804_left_eq box12112_31_gram804_right_eq box12112_31_gram805_checked box12112_31_gram826_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

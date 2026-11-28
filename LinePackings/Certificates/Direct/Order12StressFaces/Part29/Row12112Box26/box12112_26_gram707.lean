module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram665_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_26_gram707_run0 : Option (Grid 12) := box12112_26_gram707_run0Rows.map Grid.ofRows
private theorem box12112_26_gram707_run0_eq : (box12112_26_gram665_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_26_gram707_run0 := by decide +kernel

private theorem box12112_26_gram707_run : box12112_26_gram665_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_26_gram707_run0 :=
  box12112_26_gram707_run0_eq

private def box12112_26_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram707_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram707_left : Option (Grid 12) := box12112_26_gram707_leftRows.map Grid.ofRows
private theorem box12112_26_gram707_left_eq : splitChild? row12112Orientation.signs box12112_26_gram707_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram707_left := by decide +kernel

private def box12112_26_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram707_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram707_right : Option (Grid 12) := box12112_26_gram707_rightRows.map Grid.ofRows
private theorem box12112_26_gram707_right_eq : splitChild? row12112Orientation.signs box12112_26_gram707_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram707_right := by decide +kernel

private theorem box12112_26_gram708_run : box12112_26_gram707_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram707_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram707_left

private def box12112_26_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram707_left 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram708_left : Option (Grid 12) := box12112_26_gram708_leftRows.map Grid.ofRows
private theorem box12112_26_gram708_left_eq : splitChild? row12112Orientation.signs box12112_26_gram707_left 0 0 2 3 (40203911896087) false = box12112_26_gram708_left := by decide +kernel

private def box12112_26_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram707_left 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram708_right : Option (Grid 12) := box12112_26_gram708_rightRows.map Grid.ofRows
private theorem box12112_26_gram708_right_eq : splitChild? row12112Orientation.signs box12112_26_gram707_left 0 0 2 3 (40203911896087) true = box12112_26_gram708_right := by decide +kernel

private def box12112_26_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram708_left.bind (run row12112Orientation.signs 10 0xb263b3727285b2637532421072857283b1732130))).map Grid.toRows)
private def box12112_26_gram709_run0 : Option (Grid 12) := box12112_26_gram709_run0Rows.map Grid.ofRows
private theorem box12112_26_gram709_run0_eq : (box12112_26_gram708_left.bind (run row12112Orientation.signs 10 0xb263b3727285b2637532421072857283b1732130)) = box12112_26_gram709_run0 := by decide +kernel

private theorem box12112_26_gram709_run : box12112_26_gram708_left.bind (run row12112Orientation.signs 10 0xb263b3727285b2637532421072857283b1732130) = box12112_26_gram709_run0 :=
  box12112_26_gram709_run0_eq

private def box12112_26_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram709_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram709_left : Option (Grid 12) := box12112_26_gram709_leftRows.map Grid.ofRows
private theorem box12112_26_gram709_left_eq : splitChild? row12112Orientation.signs box12112_26_gram709_run0 0 0 3 6 (55482367131839) false = box12112_26_gram709_left := by decide +kernel

private def box12112_26_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram709_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram709_right : Option (Grid 12) := box12112_26_gram709_rightRows.map Grid.ofRows
private theorem box12112_26_gram709_right_eq : splitChild? row12112Orientation.signs box12112_26_gram709_run0 0 0 3 6 (55482367131839) true = box12112_26_gram709_right := by decide +kernel

private def box12112_26_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram709_left.bind (run row12112Orientation.signs 6 0xa8b5b863b563b37250626532))).map Grid.toRows)
private def box12112_26_gram710_run0 : Option (Grid 12) := box12112_26_gram710_run0Rows.map Grid.ofRows
private theorem box12112_26_gram710_run0_eq : (box12112_26_gram709_left.bind (run row12112Orientation.signs 6 0xa8b5b863b563b37250626532)) = box12112_26_gram710_run0 := by decide +kernel

private theorem box12112_26_gram710_run : box12112_26_gram709_left.bind (run row12112Orientation.signs 6 0xa8b5b863b563b37250626532) = box12112_26_gram710_run0 :=
  box12112_26_gram710_run0_eq

private def box12112_26_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram710_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram710_left : Option (Grid 12) := box12112_26_gram710_leftRows.map Grid.ofRows
private theorem box12112_26_gram710_left_eq : splitChild? row12112Orientation.signs box12112_26_gram710_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram710_left := by decide +kernel

private def box12112_26_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram710_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram710_right : Option (Grid 12) := box12112_26_gram710_rightRows.map Grid.ofRows
private theorem box12112_26_gram710_right_eq : splitChild? row12112Orientation.signs box12112_26_gram710_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram710_right := by decide +kernel

private def box12112_26_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram710_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372753272857532a28572835082))).map Grid.toRows)
private def box12112_26_gram711_run0 : Option (Grid 12) := box12112_26_gram711_run0Rows.map Grid.ofRows
private theorem box12112_26_gram711_run0_eq : (box12112_26_gram710_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372753272857532a28572835082)) = box12112_26_gram711_run0 := by decide +kernel

private theorem box12112_26_gram711_run : box12112_26_gram710_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372753272857532a28572835082) = box12112_26_gram711_run0 :=
  box12112_26_gram711_run0_eq

private def box12112_26_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram711_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram711_left : Option (Grid 12) := box12112_26_gram711_leftRows.map Grid.ofRows
private theorem box12112_26_gram711_left_eq : splitChild? row12112Orientation.signs box12112_26_gram711_run0 0 0 2 3 (33943101999207) false = box12112_26_gram711_left := by decide +kernel

private def box12112_26_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram711_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram711_right : Option (Grid 12) := box12112_26_gram711_rightRows.map Grid.ofRows
private theorem box12112_26_gram711_right_eq : splitChild? row12112Orientation.signs box12112_26_gram711_run0 0 0 2 3 (33943101999207) true = box12112_26_gram711_right := by decide +kernel

private def box12112_26_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram711_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5a15443b2b43242514051431054baa3b6b563a6b2b372b362b43242514051421054ba7285b563b2635163b372b3625062753265326132513260322130))).map Grid.toRows)
private def box12112_26_gram712_run0 : Option (Grid 12) := box12112_26_gram712_run0Rows.map Grid.ofRows
private theorem box12112_26_gram712_run0_eq : (box12112_26_gram711_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310a3b5a15443b2b43242514051431054baa3b6b563a6b2b372b362b43242514051421054ba7285b563b2635163b372b3625062753265326132513260322130)) = box12112_26_gram712_run0 := by decide +kernel

private def box12112_26_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram712_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341))).map Grid.toRows)
private def box12112_26_gram712_run32 : Option (Grid 12) := box12112_26_gram712_run32Rows.map Grid.ofRows
private theorem box12112_26_gram712_run32_eq : (box12112_26_gram712_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341)) = box12112_26_gram712_run32 := by decide +kernel

private theorem box12112_26_gram712_run : box12112_26_gram711_left.bind (run row12112Orientation.signs 37 0xb1a4b432b132a132a3414310a3b5a15443b2b43242514051431054baa3b6b563a6b2b372b362b43242514051421054ba7285b563b2635163b372b3625062753265326132513260322130) = box12112_26_gram712_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4b432b132a132a3414310a3b5a15443b2b43242514051431054baa3b6b563a6b2b372b362b43242514051421054ba7285b563b2635163b372b3625062753265326132513260322130 box12112_26_gram712_run0_eq (box12112_26_gram712_run32_eq)

def box12112_26_gram712 : Tree 12 := .close 37 0xb1a4b432b132a132a3414310a3b5a15443b2b43242514051431054baa3b6b563a6b2b372b362b43242514051421054ba7285b563b2635163b372b3625062753265326132513260322130
private theorem box12112_26_gram712_checked : box12112_26_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram711_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram712_run (by decide +kernel)

private def box12112_26_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram711_right.bind (run row12112Orientation.signs 32 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2b372806275326532b132b03242514051a1505120421054baa0b8a0b6a8b5728572838673b563b263b06350635382b8327632753265325132b032803260322130))).map Grid.toRows)
private def box12112_26_gram713_run0 : Option (Grid 12) := box12112_26_gram713_run0Rows.map Grid.ofRows
private theorem box12112_26_gram713_run0_eq : (box12112_26_gram711_right.bind (run row12112Orientation.signs 32 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2b372806275326532b132b03242514051a1505120421054baa0b8a0b6a8b5728572838673b563b263b06350635382b8327632753265325132b032803260322130)) = box12112_26_gram713_run0 := by decide +kernel

private def box12112_26_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram713_run0.bind (run row12112Orientation.signs 30 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2))).map Grid.toRows)
private def box12112_26_gram713_run32 : Option (Grid 12) := box12112_26_gram713_run32Rows.map Grid.ofRows
private theorem box12112_26_gram713_run32_eq : (box12112_26_gram713_run0.bind (run row12112Orientation.signs 30 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2)) = box12112_26_gram713_run32 := by decide +kernel

private theorem box12112_26_gram713_run : box12112_26_gram711_right.bind (run row12112Orientation.signs 62 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2b372806275326532b132b03242514051a1505120421054baa0b8a0b6a8b5728572838673b563b263b06350635382b8327632753265325132b032803260322130) = box12112_26_gram713_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2b372806275326532b132b03242514051a1505120421054baa0b8a0b6a8b5728572838673b563b263b06350635382b8327632753265325132b032803260322130 box12112_26_gram713_run0_eq (box12112_26_gram713_run32_eq)

def box12112_26_gram713 : Tree 12 := .close 62 0x43b2b372b342b4324351425154314231431054ba51bab1a4b563b26343b2b372a152b432a2b142314031a1504310a0b8a8b5b1a57285b563b26343b2b372806275326532b132b03242514051a1505120421054baa0b8a0b6a8b5728572838673b563b263b06350635382b8327632753265325132b032803260322130
private theorem box12112_26_gram713_checked : box12112_26_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram711_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram713_run (by decide +kernel)

def box12112_26_gram711 : Tree 12 := .split 15 0xb263b372b263b372b263b3727285b263b372753272857532a28572835082 2 3 (33943101999207) box12112_26_gram712 box12112_26_gram713
private theorem box12112_26_gram711_checked : box12112_26_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram710_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram711_run box12112_26_gram711_left_eq box12112_26_gram711_right_eq box12112_26_gram712_checked box12112_26_gram713_checked

private def box12112_26_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram710_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b432513242514051431054bab832b532b43240314310538643b2b372653251324031b563b26343b2b372429653869286b263b3728632a3b6a2858673b263b372763272835082))).map Grid.toRows)
private def box12112_26_gram714_run0 : Option (Grid 12) := box12112_26_gram714_run0Rows.map Grid.ofRows
private theorem box12112_26_gram714_run0_eq : (box12112_26_gram710_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b432513242514051431054bab832b532b43240314310538643b2b372653251324031b563b26343b2b372429653869286b263b3728632a3b6a2858673b263b372763272835082)) = box12112_26_gram714_run0 := by decide +kernel

private def box12112_26_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram714_run0.bind (run row12112Orientation.signs 16 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b43251324251))).map Grid.toRows)
private def box12112_26_gram714_run32 : Option (Grid 12) := box12112_26_gram714_run32Rows.map Grid.ofRows
private theorem box12112_26_gram714_run32_eq : (box12112_26_gram714_run0.bind (run row12112Orientation.signs 16 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b43251324251)) = box12112_26_gram714_run32 := by decide +kernel

private theorem box12112_26_gram714_run : box12112_26_gram710_right.bind (run row12112Orientation.signs 48 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b432513242514051431054bab832b532b43240314310538643b2b372653251324031b563b26343b2b372429653869286b263b3728632a3b6a2858673b263b372763272835082) = box12112_26_gram714_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b432513242514051431054bab832b532b43240314310538643b2b372653251324031b563b26343b2b372429653869286b263b3728632a3b6a2858673b263b372763272835082 box12112_26_gram714_run0_eq (box12112_26_gram714_run32_eq)

def box12112_26_gram714 : Tree 12 := .close 48 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5a154b86343b2b432513242514051431054bab832b532b43240314310538643b2b372653251324031b563b26343b2b372429653869286b263b3728632a3b6a2858673b263b372763272835082
private theorem box12112_26_gram714_checked : box12112_26_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram710_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram714_run (by decide +kernel)

def box12112_26_gram710 : Tree 12 := .split 6 0xa8b5b863b563b37250626532 2 8 (-152183712950926) box12112_26_gram711 box12112_26_gram714
private theorem box12112_26_gram710_checked : box12112_26_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram709_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram710_run box12112_26_gram710_left_eq box12112_26_gram710_right_eq box12112_26_gram711_checked box12112_26_gram714_checked

private def box12112_26_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram709_right.bind (run row12112Orientation.signs 29 0xa152a2b8a8b5b873b563b263b372b362a3b6b263a6b2b372a2b8a8b57285b873b5637563b263b372b362728576837563b2635163b37265326132))).map Grid.toRows)
private def box12112_26_gram715_run0 : Option (Grid 12) := box12112_26_gram715_run0Rows.map Grid.ofRows
private theorem box12112_26_gram715_run0_eq : (box12112_26_gram709_right.bind (run row12112Orientation.signs 29 0xa152a2b8a8b5b873b563b263b372b362a3b6b263a6b2b372a2b8a8b57285b873b5637563b263b372b362728576837563b2635163b37265326132)) = box12112_26_gram715_run0 := by decide +kernel

private theorem box12112_26_gram715_run : box12112_26_gram709_right.bind (run row12112Orientation.signs 29 0xa152a2b8a8b5b873b563b263b372b362a3b6b263a6b2b372a2b8a8b57285b873b5637563b263b372b362728576837563b2635163b37265326132) = box12112_26_gram715_run0 :=
  box12112_26_gram715_run0_eq

private def box12112_26_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram715_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram715_left : Option (Grid 12) := box12112_26_gram715_leftRows.map Grid.ofRows
private theorem box12112_26_gram715_left_eq : splitChild? row12112Orientation.signs box12112_26_gram715_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram715_left := by decide +kernel

private def box12112_26_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram715_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram715_right : Option (Grid 12) := box12112_26_gram715_rightRows.map Grid.ofRows
private theorem box12112_26_gram715_right_eq : splitChild? row12112Orientation.signs box12112_26_gram715_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram715_right := by decide +kernel

private def box12112_26_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram715_left.bind (run row12112Orientation.signs 18 0xa132a3b5a3b8a8b5b873b372b362b563b263b37272857563b26376b2b372a28572857283))).map Grid.toRows)
private def box12112_26_gram716_run0 : Option (Grid 12) := box12112_26_gram716_run0Rows.map Grid.ofRows
private theorem box12112_26_gram716_run0_eq : (box12112_26_gram715_left.bind (run row12112Orientation.signs 18 0xa132a3b5a3b8a8b5b873b372b362b563b263b37272857563b26376b2b372a28572857283)) = box12112_26_gram716_run0 := by decide +kernel

private theorem box12112_26_gram716_run : box12112_26_gram715_left.bind (run row12112Orientation.signs 18 0xa132a3b5a3b8a8b5b873b372b362b563b263b37272857563b26376b2b372a28572857283) = box12112_26_gram716_run0 :=
  box12112_26_gram716_run0_eq

private def box12112_26_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram716_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram716_left : Option (Grid 12) := box12112_26_gram716_leftRows.map Grid.ofRows
private theorem box12112_26_gram716_left_eq : splitChild? row12112Orientation.signs box12112_26_gram716_run0 0 0 2 3 (33943101999207) false = box12112_26_gram716_left := by decide +kernel

private def box12112_26_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram716_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram716_right : Option (Grid 12) := box12112_26_gram716_rightRows.map Grid.ofRows
private theorem box12112_26_gram716_right_eq : splitChild? row12112Orientation.signs box12112_26_gram716_run0 0 0 2 3 (33943101999207) true = box12112_26_gram716_right := by decide +kernel

private def box12112_26_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram716_left.bind (run row12112Orientation.signs 19 0x21baa165a6b3a2b3a253b372b132a321a3b8a2b8b873b2635163b372b3626532a13261322130))).map Grid.toRows)
private def box12112_26_gram717_run0 : Option (Grid 12) := box12112_26_gram717_run0Rows.map Grid.ofRows
private theorem box12112_26_gram717_run0_eq : (box12112_26_gram716_left.bind (run row12112Orientation.signs 19 0x21baa165a6b3a2b3a253b372b132a321a3b8a2b8b873b2635163b372b3626532a13261322130)) = box12112_26_gram717_run0 := by decide +kernel

private theorem box12112_26_gram717_run : box12112_26_gram716_left.bind (run row12112Orientation.signs 19 0x21baa165a6b3a2b3a253b372b132a321a3b8a2b8b873b2635163b372b3626532a13261322130) = box12112_26_gram717_run0 :=
  box12112_26_gram717_run0_eq

def box12112_26_gram717 : Tree 12 := .close 19 0x21baa165a6b3a2b3a253b372b132a321a3b8a2b8b873b2635163b372b3626532a13261322130
private theorem box12112_26_gram717_checked : box12112_26_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram716_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram717_run (by decide +kernel)

private def box12112_26_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram716_right.bind (run row12112Orientation.signs 9 0x21baa165a6b3a2b3a253b1326132a3212130))).map Grid.toRows)
private def box12112_26_gram718_run0 : Option (Grid 12) := box12112_26_gram718_run0Rows.map Grid.ofRows
private theorem box12112_26_gram718_run0_eq : (box12112_26_gram716_right.bind (run row12112Orientation.signs 9 0x21baa165a6b3a2b3a253b1326132a3212130)) = box12112_26_gram718_run0 := by decide +kernel

private theorem box12112_26_gram718_run : box12112_26_gram716_right.bind (run row12112Orientation.signs 9 0x21baa165a6b3a2b3a253b1326132a3212130) = box12112_26_gram718_run0 :=
  box12112_26_gram718_run0_eq

def box12112_26_gram718 : Tree 12 := .close 9 0x21baa165a6b3a2b3a253b1326132a3212130
private theorem box12112_26_gram718_checked : box12112_26_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram716_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram718_run (by decide +kernel)

def box12112_26_gram716 : Tree 12 := .split 18 0xa132a3b5a3b8a8b5b873b372b362b563b263b37272857563b26376b2b372a28572857283 2 3 (33943101999207) box12112_26_gram717 box12112_26_gram718
private theorem box12112_26_gram716_checked : box12112_26_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram716_run box12112_26_gram716_left_eq box12112_26_gram716_right_eq box12112_26_gram717_checked box12112_26_gram718_checked

private def box12112_26_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram715_right.bind (run row12112Orientation.signs 29 0xb1a4a1949172b432b132a13271322130a3b8a2b8429732b67496928642a586b376b382b372b3b873b263b372a2b8a8b572b37283b372b362b832))).map Grid.toRows)
private def box12112_26_gram719_run0 : Option (Grid 12) := box12112_26_gram719_run0Rows.map Grid.ofRows
private theorem box12112_26_gram719_run0_eq : (box12112_26_gram715_right.bind (run row12112Orientation.signs 29 0xb1a4a1949172b432b132a13271322130a3b8a2b8429732b67496928642a586b376b382b372b3b873b263b372a2b8a8b572b37283b372b362b832)) = box12112_26_gram719_run0 := by decide +kernel

private theorem box12112_26_gram719_run : box12112_26_gram715_right.bind (run row12112Orientation.signs 29 0xb1a4a1949172b432b132a13271322130a3b8a2b8429732b67496928642a586b376b382b372b3b873b263b372a2b8a8b572b37283b372b362b832) = box12112_26_gram719_run0 :=
  box12112_26_gram719_run0_eq

def box12112_26_gram719 : Tree 12 := .close 29 0xb1a4a1949172b432b132a13271322130a3b8a2b8429732b67496928642a586b376b382b372b3b873b263b372a2b8a8b572b37283b372b362b832
private theorem box12112_26_gram719_checked : box12112_26_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram719_run (by decide +kernel)

def box12112_26_gram715 : Tree 12 := .split 29 0xa152a2b8a8b5b873b563b263b372b362a3b6b263a6b2b372a2b8a8b57285b873b5637563b263b372b362728576837563b2635163b37265326132 2 8 (-152183712950926) box12112_26_gram716 box12112_26_gram719
private theorem box12112_26_gram715_checked : box12112_26_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram715_run box12112_26_gram715_left_eq box12112_26_gram715_right_eq box12112_26_gram716_checked box12112_26_gram719_checked

def box12112_26_gram709 : Tree 12 := .split 10 0xb263b3727285b2637532421072857283b1732130 3 6 (55482367131839) box12112_26_gram710 box12112_26_gram715
private theorem box12112_26_gram709_checked : box12112_26_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram708_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram709_run box12112_26_gram709_left_eq box12112_26_gram709_right_eq box12112_26_gram710_checked box12112_26_gram715_checked

private def box12112_26_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram708_right.bind (run row12112Orientation.signs 12 0x7532728575327285753272857283b263b162613251322130))).map Grid.toRows)
private def box12112_26_gram720_run0 : Option (Grid 12) := box12112_26_gram720_run0Rows.map Grid.ofRows
private theorem box12112_26_gram720_run0_eq : (box12112_26_gram708_right.bind (run row12112Orientation.signs 12 0x7532728575327285753272857283b263b162613251322130)) = box12112_26_gram720_run0 := by decide +kernel

private theorem box12112_26_gram720_run : box12112_26_gram708_right.bind (run row12112Orientation.signs 12 0x7532728575327285753272857283b263b162613251322130) = box12112_26_gram720_run0 :=
  box12112_26_gram720_run0_eq

private def box12112_26_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram720_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram720_left : Option (Grid 12) := box12112_26_gram720_leftRows.map Grid.ofRows
private theorem box12112_26_gram720_left_eq : splitChild? row12112Orientation.signs box12112_26_gram720_run0 0 0 3 6 (55482367131839) false = box12112_26_gram720_left := by decide +kernel

private def box12112_26_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram720_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram720_right : Option (Grid 12) := box12112_26_gram720_rightRows.map Grid.ofRows
private theorem box12112_26_gram720_right_eq : splitChild? row12112Orientation.signs box12112_26_gram720_run0 0 0 3 6 (55482367131839) true = box12112_26_gram720_right := by decide +kernel

private def box12112_26_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram720_left.bind (run row12112Orientation.signs 22 0xb032b263b372b263b372b263b372b263b372b263b372b263b063b372a0528673b2635063b372763261326032))).map Grid.toRows)
private def box12112_26_gram721_run0 : Option (Grid 12) := box12112_26_gram721_run0Rows.map Grid.ofRows
private theorem box12112_26_gram721_run0_eq : (box12112_26_gram720_left.bind (run row12112Orientation.signs 22 0xb032b263b372b263b372b263b372b263b372b263b372b263b063b372a0528673b2635063b372763261326032)) = box12112_26_gram721_run0 := by decide +kernel

private theorem box12112_26_gram721_run : box12112_26_gram720_left.bind (run row12112Orientation.signs 22 0xb032b263b372b263b372b263b372b263b372b263b372b263b063b372a0528673b2635063b372763261326032) = box12112_26_gram721_run0 :=
  box12112_26_gram721_run0_eq

private def box12112_26_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram721_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram721_left : Option (Grid 12) := box12112_26_gram721_leftRows.map Grid.ofRows
private theorem box12112_26_gram721_left_eq : splitChild? row12112Orientation.signs box12112_26_gram721_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram721_left := by decide +kernel

private def box12112_26_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram721_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram721_right : Option (Grid 12) := box12112_26_gram721_rightRows.map Grid.ofRows
private theorem box12112_26_gram721_right_eq : splitChild? row12112Orientation.signs box12112_26_gram721_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram721_right := by decide +kernel

private def box12112_26_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram721_left.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183b563b263b3729362b1329271a150a0b8a8b572859183b563b2637582b872b3729362653271325032927151207285728371835382b082508280628152b8328132))).map Grid.toRows)
private def box12112_26_gram722_run0 : Option (Grid 12) := box12112_26_gram722_run0Rows.map Grid.ofRows
private theorem box12112_26_gram722_run0_eq : (box12112_26_gram721_left.bind (run row12112Orientation.signs 32 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183b563b263b3729362b1329271a150a0b8a8b572859183b563b2637582b872b3729362653271325032927151207285728371835382b082508280628152b8328132)) = box12112_26_gram722_run0 := by decide +kernel

private def box12112_26_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram722_run0.bind (run row12112Orientation.signs 14 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183))).map Grid.toRows)
private def box12112_26_gram722_run32 : Option (Grid 12) := box12112_26_gram722_run32Rows.map Grid.ofRows
private theorem box12112_26_gram722_run32_eq : (box12112_26_gram722_run0.bind (run row12112Orientation.signs 14 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183)) = box12112_26_gram722_run32 := by decide +kernel

private theorem box12112_26_gram722_run : box12112_26_gram721_left.bind (run row12112Orientation.signs 46 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183b563b263b3729362b1329271a150a0b8a8b572859183b563b2637582b872b3729362653271325032927151207285728371835382b082508280628152b8328132) = box12112_26_gram722_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183b563b263b3729362b1329271a150a0b8a8b572859183b563b2637582b872b3729362653271325032927151207285728371835382b082508280628152b8328132 box12112_26_gram722_run0_eq (box12112_26_gram722_run32_eq)

def box12112_26_gram722 : Tree 12 := .close 46 0x51a4a1949183a1b2a1528152b132a2b15461a25151bab1a5a1949183b563b263b3729362b1329271a150a0b8a8b572859183b563b2637582b872b3729362653271325032927151207285728371835382b082508280628152b8328132
private theorem box12112_26_gram722_checked : box12112_26_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram722_run (by decide +kernel)

private def box12112_26_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram721_right.bind (run row12112Orientation.signs 6 0xb372b263b372917271327285))).map Grid.toRows)
private def box12112_26_gram723_run0 : Option (Grid 12) := box12112_26_gram723_run0Rows.map Grid.ofRows
private theorem box12112_26_gram723_run0_eq : (box12112_26_gram721_right.bind (run row12112Orientation.signs 6 0xb372b263b372917271327285)) = box12112_26_gram723_run0 := by decide +kernel

private theorem box12112_26_gram723_run : box12112_26_gram721_right.bind (run row12112Orientation.signs 6 0xb372b263b372917271327285) = box12112_26_gram723_run0 :=
  box12112_26_gram723_run0_eq

private def box12112_26_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram723_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram723_left : Option (Grid 12) := box12112_26_gram723_leftRows.map Grid.ofRows
private theorem box12112_26_gram723_left_eq : splitChild? row12112Orientation.signs box12112_26_gram723_run0 0 0 2 3 (46464721792967) false = box12112_26_gram723_left := by decide +kernel

private def box12112_26_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram723_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram723_right : Option (Grid 12) := box12112_26_gram723_rightRows.map Grid.ofRows
private theorem box12112_26_gram723_right_eq : splitChild? row12112Orientation.signs box12112_26_gram723_run0 0 0 2 3 (46464721792967) true = box12112_26_gram723_right := by decide +kernel

private def box12112_26_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram723_left.bind (run row12112Orientation.signs 16 0x51baa152b132a2b1b1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram724_run0 : Option (Grid 12) := box12112_26_gram724_run0Rows.map Grid.ofRows
private theorem box12112_26_gram724_run0_eq : (box12112_26_gram723_left.bind (run row12112Orientation.signs 16 0x51baa152b132a2b1b1a5a194b563b263b37291626532b1326132513292712130)) = box12112_26_gram724_run0 := by decide +kernel

private theorem box12112_26_gram724_run : box12112_26_gram723_left.bind (run row12112Orientation.signs 16 0x51baa152b132a2b1b1a5a194b563b263b37291626532b1326132513292712130) = box12112_26_gram724_run0 :=
  box12112_26_gram724_run0_eq

def box12112_26_gram724 : Tree 12 := .close 16 0x51baa152b132a2b1b1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_26_gram724_checked : box12112_26_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram724_run (by decide +kernel)

private def box12112_26_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram723_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram725_run0 : Option (Grid 12) := box12112_26_gram725_run0Rows.map Grid.ofRows
private theorem box12112_26_gram725_run0_eq : (box12112_26_gram723_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_26_gram725_run0 := by decide +kernel

private theorem box12112_26_gram725_run : box12112_26_gram723_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_26_gram725_run0 :=
  box12112_26_gram725_run0_eq

def box12112_26_gram725 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_26_gram725_checked : box12112_26_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram725_run (by decide +kernel)

def box12112_26_gram723 : Tree 12 := .split 6 0xb372b263b372917271327285 2 3 (46464721792967) box12112_26_gram724 box12112_26_gram725
private theorem box12112_26_gram723_checked : box12112_26_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram723_run box12112_26_gram723_left_eq box12112_26_gram723_right_eq box12112_26_gram724_checked box12112_26_gram725_checked

def box12112_26_gram721 : Tree 12 := .split 22 0xb032b263b372b263b372b263b372b263b372b263b372b263b063b372a0528673b2635063b372763261326032 2 8 (-152183712950926) box12112_26_gram722 box12112_26_gram723
private theorem box12112_26_gram721_checked : box12112_26_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram720_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram721_run box12112_26_gram721_left_eq box12112_26_gram721_right_eq box12112_26_gram722_checked box12112_26_gram723_checked

private def box12112_26_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram720_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032))).map Grid.toRows)
private def box12112_26_gram726_run0 : Option (Grid 12) := box12112_26_gram726_run0Rows.map Grid.ofRows
private theorem box12112_26_gram726_run0_eq : (box12112_26_gram720_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032)) = box12112_26_gram726_run0 := by decide +kernel

private theorem box12112_26_gram726_run : box12112_26_gram720_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032) = box12112_26_gram726_run0 :=
  box12112_26_gram726_run0_eq

private def box12112_26_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram726_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram726_left : Option (Grid 12) := box12112_26_gram726_leftRows.map Grid.ofRows
private theorem box12112_26_gram726_left_eq : splitChild? row12112Orientation.signs box12112_26_gram726_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram726_left := by decide +kernel

private def box12112_26_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram726_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram726_right : Option (Grid 12) := box12112_26_gram726_rightRows.map Grid.ofRows
private theorem box12112_26_gram726_right_eq : splitChild? row12112Orientation.signs box12112_26_gram726_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram726_right := by decide +kernel

private def box12112_26_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram726_left.bind (run row12112Orientation.signs 24 0xa0b8a8b5b563b263b3728062b8328673b263b3727632b263b3727285b2637582b37265325032728572835382b0825082))).map Grid.toRows)
private def box12112_26_gram727_run0 : Option (Grid 12) := box12112_26_gram727_run0Rows.map Grid.ofRows
private theorem box12112_26_gram727_run0_eq : (box12112_26_gram726_left.bind (run row12112Orientation.signs 24 0xa0b8a8b5b563b263b3728062b8328673b263b3727632b263b3727285b2637582b37265325032728572835382b0825082)) = box12112_26_gram727_run0 := by decide +kernel

private theorem box12112_26_gram727_run : box12112_26_gram726_left.bind (run row12112Orientation.signs 24 0xa0b8a8b5b563b263b3728062b8328673b263b3727632b263b3727285b2637582b37265325032728572835382b0825082) = box12112_26_gram727_run0 :=
  box12112_26_gram727_run0_eq

private def box12112_26_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram727_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram727_left : Option (Grid 12) := box12112_26_gram727_leftRows.map Grid.ofRows
private theorem box12112_26_gram727_left_eq : splitChild? row12112Orientation.signs box12112_26_gram727_run0 0 0 2 3 (46464721792967) false = box12112_26_gram727_left := by decide +kernel

private def box12112_26_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram727_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram727_right : Option (Grid 12) := box12112_26_gram727_rightRows.map Grid.ofRows
private theorem box12112_26_gram727_right_eq : splitChild? row12112Orientation.signs box12112_26_gram727_run0 0 0 2 3 (46464721792967) true = box12112_26_gram727_right := by decide +kernel

private def box12112_26_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram727_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130))).map Grid.toRows)
private def box12112_26_gram728_run0 : Option (Grid 12) := box12112_26_gram728_run0Rows.map Grid.ofRows
private theorem box12112_26_gram728_run0_eq : (box12112_26_gram727_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130)) = box12112_26_gram728_run0 := by decide +kernel

private theorem box12112_26_gram728_run : box12112_26_gram727_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130) = box12112_26_gram728_run0 :=
  box12112_26_gram728_run0_eq

def box12112_26_gram728 : Tree 12 := .close 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130
private theorem box12112_26_gram728_checked : box12112_26_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram727_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram728_run (by decide +kernel)

private def box12112_26_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram727_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram729_run0 : Option (Grid 12) := box12112_26_gram729_run0Rows.map Grid.ofRows
private theorem box12112_26_gram729_run0_eq : (box12112_26_gram727_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram729_run0 := by decide +kernel

private theorem box12112_26_gram729_run : box12112_26_gram727_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram729_run0 :=
  box12112_26_gram729_run0_eq

def box12112_26_gram729 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram729_checked : box12112_26_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram729_run (by decide +kernel)

def box12112_26_gram727 : Tree 12 := .split 24 0xa0b8a8b5b563b263b3728062b8328673b263b3727632b263b3727285b2637582b37265325032728572835382b0825082 2 3 (46464721792967) box12112_26_gram728 box12112_26_gram729
private theorem box12112_26_gram727_checked : box12112_26_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram727_run box12112_26_gram727_left_eq box12112_26_gram727_right_eq box12112_26_gram728_checked box12112_26_gram729_checked

private def box12112_26_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram726_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_26_gram730_run0 : Option (Grid 12) := box12112_26_gram730_run0Rows.map Grid.ofRows
private theorem box12112_26_gram730_run0_eq : (box12112_26_gram726_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_26_gram730_run0 := by decide +kernel

private theorem box12112_26_gram730_run : box12112_26_gram726_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_26_gram730_run0 :=
  box12112_26_gram730_run0_eq

private def box12112_26_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram730_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram730_left : Option (Grid 12) := box12112_26_gram730_leftRows.map Grid.ofRows
private theorem box12112_26_gram730_left_eq : splitChild? row12112Orientation.signs box12112_26_gram730_run0 0 0 2 3 (46464721792967) false = box12112_26_gram730_left := by decide +kernel

private def box12112_26_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram730_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram730_right : Option (Grid 12) := box12112_26_gram730_rightRows.map Grid.ofRows
private theorem box12112_26_gram730_right_eq : splitChild? row12112Orientation.signs box12112_26_gram730_run0 0 0 2 3 (46464721792967) true = box12112_26_gram730_right := by decide +kernel

private def box12112_26_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram730_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b1b1a5a194b563b3729162b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram731_run0 : Option (Grid 12) := box12112_26_gram731_run0Rows.map Grid.ofRows
private theorem box12112_26_gram731_run0_eq : (box12112_26_gram730_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b1b1a5a194b563b3729162b1326132513292712130)) = box12112_26_gram731_run0 := by decide +kernel

private theorem box12112_26_gram731_run : box12112_26_gram730_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b132a2b1b1a5a194b563b3729162b1326132513292712130) = box12112_26_gram731_run0 :=
  box12112_26_gram731_run0_eq

def box12112_26_gram731 : Tree 12 := .close 15 0x51bab1a5a152b132a2b1b1a5a194b563b3729162b1326132513292712130
private theorem box12112_26_gram731_checked : box12112_26_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram730_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram731_run (by decide +kernel)

private def box12112_26_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram730_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram732_run0 : Option (Grid 12) := box12112_26_gram732_run0Rows.map Grid.ofRows
private theorem box12112_26_gram732_run0_eq : (box12112_26_gram730_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130)) = box12112_26_gram732_run0 := by decide +kernel

private theorem box12112_26_gram732_run : box12112_26_gram730_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130) = box12112_26_gram732_run0 :=
  box12112_26_gram732_run0_eq

def box12112_26_gram732 : Tree 12 := .close 11 0x51bab1a5a194b56391626532b1326132513292712130
private theorem box12112_26_gram732_checked : box12112_26_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram730_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram732_run (by decide +kernel)

def box12112_26_gram730 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (46464721792967) box12112_26_gram731 box12112_26_gram732
private theorem box12112_26_gram730_checked : box12112_26_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram730_run box12112_26_gram730_left_eq box12112_26_gram730_right_eq box12112_26_gram731_checked box12112_26_gram732_checked

def box12112_26_gram726 : Tree 12 := .split 6 0xb063b372a052b26350636032 2 8 (-152183712950926) box12112_26_gram727 box12112_26_gram730
private theorem box12112_26_gram726_checked : box12112_26_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram720_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram726_run box12112_26_gram726_left_eq box12112_26_gram726_right_eq box12112_26_gram727_checked box12112_26_gram730_checked

def box12112_26_gram720 : Tree 12 := .split 12 0x7532728575327285753272857283b263b162613251322130 3 6 (55482367131839) box12112_26_gram721 box12112_26_gram726
private theorem box12112_26_gram720_checked : box12112_26_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram708_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram720_run box12112_26_gram720_left_eq box12112_26_gram720_right_eq box12112_26_gram721_checked box12112_26_gram726_checked

def box12112_26_gram708 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram709 box12112_26_gram720
private theorem box12112_26_gram708_checked : box12112_26_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram708_run box12112_26_gram708_left_eq box12112_26_gram708_right_eq box12112_26_gram709_checked box12112_26_gram720_checked

private def box12112_26_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram707_right.bind (run row12112Orientation.signs 4 0x7283b173b2637285))).map Grid.toRows)
private def box12112_26_gram733_run0 : Option (Grid 12) := box12112_26_gram733_run0Rows.map Grid.ofRows
private theorem box12112_26_gram733_run0_eq : (box12112_26_gram707_right.bind (run row12112Orientation.signs 4 0x7283b173b2637285)) = box12112_26_gram733_run0 := by decide +kernel

private theorem box12112_26_gram733_run : box12112_26_gram707_right.bind (run row12112Orientation.signs 4 0x7283b173b2637285) = box12112_26_gram733_run0 :=
  box12112_26_gram733_run0_eq

private def box12112_26_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram733_run0 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram733_left : Option (Grid 12) := box12112_26_gram733_leftRows.map Grid.ofRows
private theorem box12112_26_gram733_left_eq : splitChild? row12112Orientation.signs box12112_26_gram733_run0 0 0 2 3 (40203911896087) false = box12112_26_gram733_left := by decide +kernel

private def box12112_26_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram733_run0 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram733_right : Option (Grid 12) := box12112_26_gram733_rightRows.map Grid.ofRows
private theorem box12112_26_gram733_right_eq : splitChild? row12112Orientation.signs box12112_26_gram733_run0 0 0 2 3 (40203911896087) true = box12112_26_gram733_right := by decide +kernel

private def box12112_26_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram733_left.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b863b563b372b832a6326532b132813261325132a3b65386b26381636382b37286327283b2637263b372865265322130))).map Grid.toRows)
private def box12112_26_gram734_run0 : Option (Grid 12) := box12112_26_gram734_run0Rows.map Grid.ofRows
private theorem box12112_26_gram734_run0_eq : (box12112_26_gram733_left.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b863b563b372b832a6326532b132813261325132a3b65386b26381636382b37286327283b2637263b372865265322130)) = box12112_26_gram734_run0 := by decide +kernel

private theorem box12112_26_gram734_run : box12112_26_gram733_left.bind (run row12112Orientation.signs 28 0x51baa1b8a186a8b5b863b563b372b832a6326532b132813261325132a3b65386b26381636382b37286327283b2637263b372865265322130) = box12112_26_gram734_run0 :=
  box12112_26_gram734_run0_eq

def box12112_26_gram734 : Tree 12 := .close 28 0x51baa1b8a186a8b5b863b563b372b832a6326532b132813261325132a3b65386b26381636382b37286327283b2637263b372865265322130
private theorem box12112_26_gram734_checked : box12112_26_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram734_run (by decide +kernel)

private def box12112_26_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram733_right.bind (run row12112Orientation.signs 11 0xb3728673b263b372763242107283b263b37251322130))).map Grid.toRows)
private def box12112_26_gram735_run0 : Option (Grid 12) := box12112_26_gram735_run0Rows.map Grid.ofRows
private theorem box12112_26_gram735_run0_eq : (box12112_26_gram733_right.bind (run row12112Orientation.signs 11 0xb3728673b263b372763242107283b263b37251322130)) = box12112_26_gram735_run0 := by decide +kernel

private theorem box12112_26_gram735_run : box12112_26_gram733_right.bind (run row12112Orientation.signs 11 0xb3728673b263b372763242107283b263b37251322130) = box12112_26_gram735_run0 :=
  box12112_26_gram735_run0_eq

private def box12112_26_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram735_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram735_left : Option (Grid 12) := box12112_26_gram735_leftRows.map Grid.ofRows
private theorem box12112_26_gram735_left_eq : splitChild? row12112Orientation.signs box12112_26_gram735_run0 0 0 3 6 (55482367131839) false = box12112_26_gram735_left := by decide +kernel

private def box12112_26_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram735_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram735_right : Option (Grid 12) := box12112_26_gram735_rightRows.map Grid.ofRows
private theorem box12112_26_gram735_right_eq : splitChild? row12112Orientation.signs box12112_26_gram735_run0 0 0 3 6 (55482367131839) true = box12112_26_gram735_right := by decide +kernel

private def box12112_26_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram735_left.bind (run row12112Orientation.signs 32 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2a152513264816451425140315496a25343b2b37264514251549695865386a3b5b563b2637263b372653281325132a3b6538692867683b2638163a63286326132))).map Grid.toRows)
private def box12112_26_gram736_run0 : Option (Grid 12) := box12112_26_gram736_run0Rows.map Grid.ofRows
private theorem box12112_26_gram736_run0_eq : (box12112_26_gram735_left.bind (run row12112Orientation.signs 32 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2a152513264816451425140315496a25343b2b37264514251549695865386a3b5b563b2637263b372653281325132a3b6538692867683b2638163a63286326132)) = box12112_26_gram736_run0 := by decide +kernel

private def box12112_26_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram736_run0.bind (run row12112Orientation.signs 21 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2))).map Grid.toRows)
private def box12112_26_gram736_run32 : Option (Grid 12) := box12112_26_gram736_run32Rows.map Grid.ofRows
private theorem box12112_26_gram736_run32_eq : (box12112_26_gram736_run0.bind (run row12112Orientation.signs 21 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2)) = box12112_26_gram736_run32 := by decide +kernel

private theorem box12112_26_gram736_run : box12112_26_gram735_left.bind (run row12112Orientation.signs 53 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2a152513264816451425140315496a25343b2b37264514251549695865386a3b5b563b2637263b372653281325132a3b6538692867683b2638163a63286326132) = box12112_26_gram736_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2a152513264816451425140315496a25343b2b37264514251549695865386a3b5b563b2637263b372653281325132a3b6538692867683b2638163a63286326132 box12112_26_gram736_run0_eq (box12112_26_gram736_run32_eq)

def box12112_26_gram736 : Tree 12 := .close 53 0x42b3426364514351431054ba51bab432b132a13242514031431054964296a3b5a365a265b563b26343b2a152513264816451425140315496a25343b2b37264514251549695865386a3b5b563b2637263b372653281325132a3b6538692867683b2638163a63286326132
private theorem box12112_26_gram736_checked : box12112_26_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram735_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram736_run (by decide +kernel)

private def box12112_26_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram735_right.bind (run row12112Orientation.signs 32 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8549642965386a8b58465b863b563b26343b2b372b832653281325132645142515496958653869286b26372638163b3728632a3b676838673b263763265326132))).map Grid.toRows)
private def box12112_26_gram737_run0 : Option (Grid 12) := box12112_26_gram737_run0Rows.map Grid.ofRows
private theorem box12112_26_gram737_run0_eq : (box12112_26_gram735_right.bind (run row12112Orientation.signs 32 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8549642965386a8b58465b863b563b26343b2b372b832653281325132645142515496958653869286b26372638163b3728632a3b676838673b263763265326132)) = box12112_26_gram737_run0 := by decide +kernel

private def box12112_26_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram737_run0.bind (run row12112Orientation.signs 27 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8))).map Grid.toRows)
private def box12112_26_gram737_run32 : Option (Grid 12) := box12112_26_gram737_run32Rows.map Grid.ofRows
private theorem box12112_26_gram737_run32_eq : (box12112_26_gram737_run0.bind (run row12112Orientation.signs 27 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8)) = box12112_26_gram737_run32 := by decide +kernel

private theorem box12112_26_gram737_run : box12112_26_gram735_right.bind (run row12112Orientation.signs 59 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8549642965386a8b58465b863b563b26343b2b372b832653281325132645142515496958653869286b26372638163b3728632a3b676838673b263763265326132) = box12112_26_gram737_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8549642965386a8b58465b863b563b26343b2b372b832653281325132645142515496958653869286b26372638163b3728632a3b676838673b263763265326132 box12112_26_gram737_run0_eq (box12112_26_gram737_run32_eq)

def box12112_26_gram737 : Tree 12 := .close 59 0xba4343b2b372b342b4324351a34142314321431051ba549642969586a3b5b563b26343b2b372a1526532b1325132648142514031a2b8549642965386a8b58465b863b563b26343b2b372b832653281325132645142515496958653869286b26372638163b3728632a3b676838673b263763265326132
private theorem box12112_26_gram737_checked : box12112_26_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram735_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram737_run (by decide +kernel)

def box12112_26_gram735 : Tree 12 := .split 11 0xb3728673b263b372763242107283b263b37251322130 3 6 (55482367131839) box12112_26_gram736 box12112_26_gram737
private theorem box12112_26_gram735_checked : box12112_26_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram733_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram735_run box12112_26_gram735_left_eq box12112_26_gram735_right_eq box12112_26_gram736_checked box12112_26_gram737_checked

def box12112_26_gram733 : Tree 12 := .split 4 0x7283b173b2637285 2 3 (40203911896087) box12112_26_gram734 box12112_26_gram735
private theorem box12112_26_gram733_checked : box12112_26_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram707_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram733_run box12112_26_gram733_left_eq box12112_26_gram733_right_eq box12112_26_gram734_checked box12112_26_gram735_checked

def box12112_26_gram707 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-140865401964690) box12112_26_gram708 box12112_26_gram733
theorem box12112_26_gram707_checked : box12112_26_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram707_run box12112_26_gram707_left_eq box12112_26_gram707_right_eq box12112_26_gram708_checked box12112_26_gram733_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_25_gram224_run : box12112_25_gram223_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram223_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram223_left

private def box12112_25_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_left 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram224_left : Option (Grid 12) := box12112_25_gram224_leftRows.map Grid.ofRows
private theorem box12112_25_gram224_left_eq : splitChild? row12112Orientation.signs box12112_25_gram223_left 0 0 2 3 (39795909543796) false = box12112_25_gram224_left := by decide +kernel

private def box12112_25_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram223_left 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram224_right : Option (Grid 12) := box12112_25_gram224_rightRows.map Grid.ofRows
private theorem box12112_25_gram224_right_eq : splitChild? row12112Orientation.signs box12112_25_gram223_left 0 0 2 3 (39795909543796) true = box12112_25_gram224_right := by decide +kernel

private def box12112_25_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram224_left.bind (run row12112Orientation.signs 3 0x763272832130))).map Grid.toRows)
private def box12112_25_gram225_run0 : Option (Grid 12) := box12112_25_gram225_run0Rows.map Grid.ofRows
private theorem box12112_25_gram225_run0_eq : (box12112_25_gram224_left.bind (run row12112Orientation.signs 3 0x763272832130)) = box12112_25_gram225_run0 := by decide +kernel

private theorem box12112_25_gram225_run : box12112_25_gram224_left.bind (run row12112Orientation.signs 3 0x763272832130) = box12112_25_gram225_run0 :=
  box12112_25_gram225_run0_eq

private def box12112_25_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram225_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram225_left : Option (Grid 12) := box12112_25_gram225_leftRows.map Grid.ofRows
private theorem box12112_25_gram225_left_eq : splitChild? row12112Orientation.signs box12112_25_gram225_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram225_left := by decide +kernel

private def box12112_25_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram225_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram225_right : Option (Grid 12) := box12112_25_gram225_rightRows.map Grid.ofRows
private theorem box12112_25_gram225_right_eq : splitChild? row12112Orientation.signs box12112_25_gram225_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram225_right := by decide +kernel

private def box12112_25_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram225_left.bind (run row12112Orientation.signs 3 0x756372636532))).map Grid.toRows)
private def box12112_25_gram226_run0 : Option (Grid 12) := box12112_25_gram226_run0Rows.map Grid.ofRows
private theorem box12112_25_gram226_run0_eq : (box12112_25_gram225_left.bind (run row12112Orientation.signs 3 0x756372636532)) = box12112_25_gram226_run0 := by decide +kernel

private theorem box12112_25_gram226_run : box12112_25_gram225_left.bind (run row12112Orientation.signs 3 0x756372636532) = box12112_25_gram226_run0 :=
  box12112_25_gram226_run0_eq

private def box12112_25_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram226_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram226_left : Option (Grid 12) := box12112_25_gram226_leftRows.map Grid.ofRows
private theorem box12112_25_gram226_left_eq : splitChild? row12112Orientation.signs box12112_25_gram226_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram226_left := by decide +kernel

private def box12112_25_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram226_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram226_right : Option (Grid 12) := box12112_25_gram226_rightRows.map Grid.ofRows
private theorem box12112_25_gram226_right_eq : splitChild? row12112Orientation.signs box12112_25_gram226_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram226_right := by decide +kernel

private theorem box12112_25_gram227_run : box12112_25_gram226_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram226_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram226_left

private def box12112_25_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram226_left 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram227_left : Option (Grid 12) := box12112_25_gram227_leftRows.map Grid.ofRows
private theorem box12112_25_gram227_left_eq : splitChild? row12112Orientation.signs box12112_25_gram226_left 0 0 2 3 (33465446947437) false = box12112_25_gram227_left := by decide +kernel

private def box12112_25_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram226_left 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram227_right : Option (Grid 12) := box12112_25_gram227_rightRows.map Grid.ofRows
private theorem box12112_25_gram227_right_eq : splitChild? row12112Orientation.signs box12112_25_gram226_left 0 0 2 3 (33465446947437) true = box12112_25_gram227_right := by decide +kernel

private def box12112_25_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram227_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130))).map Grid.toRows)
private def box12112_25_gram228_run0 : Option (Grid 12) := box12112_25_gram228_run0Rows.map Grid.ofRows
private theorem box12112_25_gram228_run0_eq : (box12112_25_gram227_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130)) = box12112_25_gram228_run0 := by decide +kernel

private theorem box12112_25_gram228_run : box12112_25_gram227_left.bind (run row12112Orientation.signs 7 0x7285753271327283865286322130) = box12112_25_gram228_run0 :=
  box12112_25_gram228_run0_eq

private def box12112_25_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram228_run0 0 0 3 6 (-21638808480306) false).map Grid.toRows)
private def box12112_25_gram228_left : Option (Grid 12) := box12112_25_gram228_leftRows.map Grid.ofRows
private theorem box12112_25_gram228_left_eq : splitChild? row12112Orientation.signs box12112_25_gram228_run0 0 0 3 6 (-21638808480306) false = box12112_25_gram228_left := by decide +kernel

private def box12112_25_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram228_run0 0 0 3 6 (-21638808480306) true).map Grid.toRows)
private def box12112_25_gram228_right : Option (Grid 12) := box12112_25_gram228_rightRows.map Grid.ofRows
private theorem box12112_25_gram228_right_eq : splitChild? row12112Orientation.signs box12112_25_gram228_run0 0 0 3 6 (-21638808480306) true = box12112_25_gram228_right := by decide +kernel

private def box12112_25_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram228_left.bind (run row12112Orientation.signs 3 0x763261326032))).map Grid.toRows)
private def box12112_25_gram229_run0 : Option (Grid 12) := box12112_25_gram229_run0Rows.map Grid.ofRows
private theorem box12112_25_gram229_run0_eq : (box12112_25_gram228_left.bind (run row12112Orientation.signs 3 0x763261326032)) = box12112_25_gram229_run0 := by decide +kernel

private theorem box12112_25_gram229_run : box12112_25_gram228_left.bind (run row12112Orientation.signs 3 0x763261326032) = box12112_25_gram229_run0 :=
  box12112_25_gram229_run0_eq

private def box12112_25_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram229_run0 0 0 2 8 (-157556172109952) false).map Grid.toRows)
private def box12112_25_gram229_left : Option (Grid 12) := box12112_25_gram229_leftRows.map Grid.ofRows
private theorem box12112_25_gram229_left_eq : splitChild? row12112Orientation.signs box12112_25_gram229_run0 0 0 2 8 (-157556172109952) false = box12112_25_gram229_left := by decide +kernel

private def box12112_25_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram229_run0 0 0 2 8 (-157556172109952) true).map Grid.toRows)
private def box12112_25_gram229_right : Option (Grid 12) := box12112_25_gram229_rightRows.map Grid.ofRows
private theorem box12112_25_gram229_right_eq : splitChild? row12112Orientation.signs box12112_25_gram229_run0 0 0 2 8 (-157556172109952) true = box12112_25_gram229_right := by decide +kernel

private def box12112_25_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram229_left.bind (run row12112Orientation.signs 32 0xb263b372b2635163b372a0b7b263b063b372a721b263b372a285b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b263917275326532713270329286b3767285768375837283538250828632))).map Grid.toRows)
private def box12112_25_gram230_run0 : Option (Grid 12) := box12112_25_gram230_run0Rows.map Grid.ofRows
private theorem box12112_25_gram230_run0_eq : (box12112_25_gram229_left.bind (run row12112Orientation.signs 32 0xb263b372b2635163b372a0b7b263b063b372a721b263b372a285b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b263917275326532713270329286b3767285768375837283538250828632)) = box12112_25_gram230_run0 := by decide +kernel

private def box12112_25_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram230_run0.bind (run row12112Orientation.signs 12 0xb263b372b2635163b372a0b7b263b063b372a721b263b372))).map Grid.toRows)
private def box12112_25_gram230_run32 : Option (Grid 12) := box12112_25_gram230_run32Rows.map Grid.ofRows
private theorem box12112_25_gram230_run32_eq : (box12112_25_gram230_run0.bind (run row12112Orientation.signs 12 0xb263b372b2635163b372a0b7b263b063b372a721b263b372)) = box12112_25_gram230_run32 := by decide +kernel

private theorem box12112_25_gram230_run : box12112_25_gram229_left.bind (run row12112Orientation.signs 44 0xb263b372b2635163b372a0b7b263b063b372a721b263b372a285b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b263917275326532713270329286b3767285768375837283538250828632) = box12112_25_gram230_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb263b372b2635163b372a0b7b263b063b372a721b263b372a285b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b263917275326532713270329286b3767285768375837283538250828632 box12112_25_gram230_run0_eq (box12112_25_gram230_run32_eq)

private def box12112_25_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram230_run32 0 0 2 3 (30300215649257) false).map Grid.toRows)
private def box12112_25_gram230_left : Option (Grid 12) := box12112_25_gram230_leftRows.map Grid.ofRows
private theorem box12112_25_gram230_left_eq : splitChild? row12112Orientation.signs box12112_25_gram230_run32 0 0 2 3 (30300215649257) false = box12112_25_gram230_left := by decide +kernel

private def box12112_25_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram230_run32 0 0 2 3 (30300215649257) true).map Grid.toRows)
private def box12112_25_gram230_right : Option (Grid 12) := box12112_25_gram230_rightRows.map Grid.ofRows
private theorem box12112_25_gram230_right_eq : splitChild? row12112Orientation.signs box12112_25_gram230_run32 0 0 2 3 (30300215649257) true = box12112_25_gram230_right := by decide +kernel

private def box12112_25_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram230_left.bind (run row12112Orientation.signs 29 0xb1a2a152b132a2b1a251a15051baa1b8a0b8a8b5b1a5b563b26381635163b0635382b872b372a172506286326532b132613280326032a0512130))).map Grid.toRows)
private def box12112_25_gram231_run0 : Option (Grid 12) := box12112_25_gram231_run0Rows.map Grid.ofRows
private theorem box12112_25_gram231_run0_eq : (box12112_25_gram230_left.bind (run row12112Orientation.signs 29 0xb1a2a152b132a2b1a251a15051baa1b8a0b8a8b5b1a5b563b26381635163b0635382b872b372a172506286326532b132613280326032a0512130)) = box12112_25_gram231_run0 := by decide +kernel

private theorem box12112_25_gram231_run : box12112_25_gram230_left.bind (run row12112Orientation.signs 29 0xb1a2a152b132a2b1a251a15051baa1b8a0b8a8b5b1a5b563b26381635163b0635382b872b372a172506286326532b132613280326032a0512130) = box12112_25_gram231_run0 :=
  box12112_25_gram231_run0_eq

def box12112_25_gram231 : Tree 12 := .close 29 0xb1a2a152b132a2b1a251a15051baa1b8a0b8a8b5b1a5b563b26381635163b0635382b872b372a172506286326532b132613280326032a0512130
private theorem box12112_25_gram231_checked : box12112_25_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram231_run (by decide +kernel)

private def box12112_25_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram230_right.bind (run row12112Orientation.signs 13 0x51baa1b7b1a5b5635382b372a1726532b13271325132a7212130))).map Grid.toRows)
private def box12112_25_gram232_run0 : Option (Grid 12) := box12112_25_gram232_run0Rows.map Grid.ofRows
private theorem box12112_25_gram232_run0_eq : (box12112_25_gram230_right.bind (run row12112Orientation.signs 13 0x51baa1b7b1a5b5635382b372a1726532b13271325132a7212130)) = box12112_25_gram232_run0 := by decide +kernel

private theorem box12112_25_gram232_run : box12112_25_gram230_right.bind (run row12112Orientation.signs 13 0x51baa1b7b1a5b5635382b372a1726532b13271325132a7212130) = box12112_25_gram232_run0 :=
  box12112_25_gram232_run0_eq

def box12112_25_gram232 : Tree 12 := .close 13 0x51baa1b7b1a5b5635382b372a1726532b13271325132a7212130
private theorem box12112_25_gram232_checked : box12112_25_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram232_run (by decide +kernel)

def box12112_25_gram230 : Tree 12 := .split 44 0xb263b372b2635163b372a0b7b263b063b372a721b263b372a285b263b372b863b263b163b372b263b372b263b372b263b372b263b3727285a194b263917275326532713270329286b3767285768375837283538250828632 2 3 (30300215649257) box12112_25_gram231 box12112_25_gram232
private theorem box12112_25_gram230_checked : box12112_25_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram230_run box12112_25_gram230_left_eq box12112_25_gram230_right_eq box12112_25_gram231_checked box12112_25_gram232_checked

private def box12112_25_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram229_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b563b372b172a194b863b263b1635163b372917265329286b27676837283816353828632))).map Grid.toRows)
private def box12112_25_gram233_run0 : Option (Grid 12) := box12112_25_gram233_run0Rows.map Grid.ofRows
private theorem box12112_25_gram233_run0_eq : (box12112_25_gram229_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b563b372b172a194b863b263b1635163b372917265329286b27676837283816353828632)) = box12112_25_gram233_run0 := by decide +kernel

private theorem box12112_25_gram233_run : box12112_25_gram229_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b563b372b172a194b863b263b1635163b372917265329286b27676837283816353828632) = box12112_25_gram233_run0 :=
  box12112_25_gram233_run0_eq

def box12112_25_gram233 : Tree 12 := .close 22 0x51baa1b8a8b5b1a5b563b372b172a194b863b263b1635163b372917265329286b27676837283816353828632
private theorem box12112_25_gram233_checked : box12112_25_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram233_run (by decide +kernel)

def box12112_25_gram229 : Tree 12 := .split 3 0x763261326032 2 8 (-157556172109952) box12112_25_gram230 box12112_25_gram233
private theorem box12112_25_gram229_checked : box12112_25_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram229_run box12112_25_gram229_left_eq box12112_25_gram229_right_eq box12112_25_gram230_checked box12112_25_gram233_checked

private def box12112_25_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram228_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032))).map Grid.toRows)
private def box12112_25_gram234_run0 : Option (Grid 12) := box12112_25_gram234_run0Rows.map Grid.ofRows
private theorem box12112_25_gram234_run0_eq : (box12112_25_gram228_right.bind (run row12112Orientation.signs 32 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032)) = box12112_25_gram234_run0 := by decide +kernel

private def box12112_25_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram234_run0.bind (run row12112Orientation.signs 4 0xa8b5b863b563b263))).map Grid.toRows)
private def box12112_25_gram234_run32 : Option (Grid 12) := box12112_25_gram234_run32Rows.map Grid.ofRows
private theorem box12112_25_gram234_run32_eq : (box12112_25_gram234_run0.bind (run row12112Orientation.signs 4 0xa8b5b863b563b263)) = box12112_25_gram234_run32 := by decide +kernel

private theorem box12112_25_gram234_run : box12112_25_gram228_right.bind (run row12112Orientation.signs 36 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032) = box12112_25_gram234_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032 box12112_25_gram234_run0_eq (box12112_25_gram234_run32_eq)

private def box12112_25_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram234_run32 0 0 2 8 (-157556172109952) false).map Grid.toRows)
private def box12112_25_gram234_left : Option (Grid 12) := box12112_25_gram234_leftRows.map Grid.ofRows
private theorem box12112_25_gram234_left_eq : splitChild? row12112Orientation.signs box12112_25_gram234_run32 0 0 2 8 (-157556172109952) false = box12112_25_gram234_left := by decide +kernel

private def box12112_25_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram234_run32 0 0 2 8 (-157556172109952) true).map Grid.toRows)
private def box12112_25_gram234_right : Option (Grid 12) := box12112_25_gram234_rightRows.map Grid.ofRows
private theorem box12112_25_gram234_right_eq : splitChild? row12112Orientation.signs box12112_25_gram234_run32 0 0 2 8 (-157556172109952) true = box12112_25_gram234_right := by decide +kernel

private def box12112_25_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram234_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857285a1947683758372839183b863b2638163516353825082b37286328032))).map Grid.toRows)
private def box12112_25_gram235_run0 : Option (Grid 12) := box12112_25_gram235_run0Rows.map Grid.ofRows
private theorem box12112_25_gram235_run0_eq : (box12112_25_gram234_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857285a1947683758372839183b863b2638163516353825082b37286328032)) = box12112_25_gram235_run0 := by decide +kernel

private def box12112_25_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram235_run0.bind (run row12112Orientation.signs 16 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285))).map Grid.toRows)
private def box12112_25_gram235_run32 : Option (Grid 12) := box12112_25_gram235_run32Rows.map Grid.ofRows
private theorem box12112_25_gram235_run32_eq : (box12112_25_gram235_run0.bind (run row12112Orientation.signs 16 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285)) = box12112_25_gram235_run32 := by decide +kernel

private theorem box12112_25_gram235_run : box12112_25_gram234_left.bind (run row12112Orientation.signs 48 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857285a1947683758372839183b863b2638163516353825082b37286328032) = box12112_25_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857285a1947683758372839183b863b2638163516353825082b37286328032 box12112_25_gram235_run0_eq (box12112_25_gram235_run32_eq)

def box12112_25_gram235 : Tree 12 := .close 48 0x51baa1b7b1a5a194b563b3727132a941a721a15051baa0b8a8b5b1a5a2857285a194b5637563b2635163b063b872b372a17291726532b1327132a0519286a8b5a2857285a1947683758372839183b863b2638163516353825082b37286328032
private theorem box12112_25_gram235_checked : box12112_25_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram235_run (by decide +kernel)

private def box12112_25_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram234_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b563b372b1729172928672838163516365828632))).map Grid.toRows)
private def box12112_25_gram236_run0 : Option (Grid 12) := box12112_25_gram236_run0Rows.map Grid.ofRows
private theorem box12112_25_gram236_run0_eq : (box12112_25_gram234_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b563b372b1729172928672838163516365828632)) = box12112_25_gram236_run0 := by decide +kernel

private theorem box12112_25_gram236_run : box12112_25_gram234_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b563b372b1729172928672838163516365828632) = box12112_25_gram236_run0 :=
  box12112_25_gram236_run0_eq

def box12112_25_gram236 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b863b563b372b1729172928672838163516365828632
private theorem box12112_25_gram236_checked : box12112_25_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram236_run (by decide +kernel)

def box12112_25_gram234 : Tree 12 := .split 36 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b2639582b3729271b2639172a0529286b376506286527632653261326032 2 8 (-157556172109952) box12112_25_gram235 box12112_25_gram236
private theorem box12112_25_gram234_checked : box12112_25_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram234_run box12112_25_gram234_left_eq box12112_25_gram234_right_eq box12112_25_gram235_checked box12112_25_gram236_checked

def box12112_25_gram228 : Tree 12 := .split 7 0x7285753271327283865286322130 3 6 (-21638808480306) box12112_25_gram229 box12112_25_gram234
private theorem box12112_25_gram228_checked : box12112_25_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram228_run box12112_25_gram228_left_eq box12112_25_gram228_right_eq box12112_25_gram229_checked box12112_25_gram234_checked

private def box12112_25_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram227_right.bind (run row12112Orientation.signs 32 0x619464916481648061978196978391838692936284919271619772859183718393627632927175218196928672857283918393628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_25_gram237_run0 : Option (Grid 12) := box12112_25_gram237_run0Rows.map Grid.ofRows
private theorem box12112_25_gram237_run0_eq : (box12112_25_gram227_right.bind (run row12112Orientation.signs 32 0x619464916481648061978196978391838692936284919271619772859183718393627632927175218196928672857283918393628652815286327532653281327132613251328032603292712130)) = box12112_25_gram237_run0 := by decide +kernel

private def box12112_25_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram237_run0.bind (run row12112Orientation.signs 7 0x6194649164816480619781969783))).map Grid.toRows)
private def box12112_25_gram237_run32 : Option (Grid 12) := box12112_25_gram237_run32Rows.map Grid.ofRows
private theorem box12112_25_gram237_run32_eq : (box12112_25_gram237_run0.bind (run row12112Orientation.signs 7 0x6194649164816480619781969783)) = box12112_25_gram237_run32 := by decide +kernel

private theorem box12112_25_gram237_run : box12112_25_gram227_right.bind (run row12112Orientation.signs 39 0x619464916481648061978196978391838692936284919271619772859183718393627632927175218196928672857283918393628652815286327532653281327132613251328032603292712130) = box12112_25_gram237_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464916481648061978196978391838692936284919271619772859183718393627632927175218196928672857283918393628652815286327532653281327132613251328032603292712130 box12112_25_gram237_run0_eq (box12112_25_gram237_run32_eq)

def box12112_25_gram237 : Tree 12 := .close 39 0x619464916481648061978196978391838692936284919271619772859183718393627632927175218196928672857283918393628652815286327532653281327132613251328032603292712130
private theorem box12112_25_gram237_checked : box12112_25_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram237_run (by decide +kernel)

def box12112_25_gram227 : Tree 12 := .split 0 0x0 2 3 (33465446947437) box12112_25_gram228 box12112_25_gram237
private theorem box12112_25_gram227_checked : box12112_25_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram227_run box12112_25_gram227_left_eq box12112_25_gram227_right_eq box12112_25_gram228_checked box12112_25_gram237_checked

private def box12112_25_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram226_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2639286b376b1657683917286327132728353828652))).map Grid.toRows)
private def box12112_25_gram238_run0 : Option (Grid 12) := box12112_25_gram238_run0Rows.map Grid.ofRows
private theorem box12112_25_gram238_run0_eq : (box12112_25_gram226_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2639286b376b1657683917286327132728353828652)) = box12112_25_gram238_run0 := by decide +kernel

private theorem box12112_25_gram238_run : box12112_25_gram226_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b2639286b376b1657683917286327132728353828652) = box12112_25_gram238_run0 :=
  box12112_25_gram238_run0_eq

private def box12112_25_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram238_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram238_left : Option (Grid 12) := box12112_25_gram238_leftRows.map Grid.ofRows
private theorem box12112_25_gram238_left_eq : splitChild? row12112Orientation.signs box12112_25_gram238_run0 0 0 2 3 (33465446947437) false = box12112_25_gram238_left := by decide +kernel

private def box12112_25_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram238_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram238_right : Option (Grid 12) := box12112_25_gram238_rightRows.map Grid.ofRows
private theorem box12112_25_gram238_right_eq : splitChild? row12112Orientation.signs box12112_25_gram238_run0 0 0 2 3 (33465446947437) true = box12112_25_gram238_right := by decide +kernel

private def box12112_25_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram238_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324251431054ba51baa187a8b5a7b5b263b372b832b532b432b1324251405154bab563b2635163b372753265327132513242107283b26381635382b3728632613250322130))).map Grid.toRows)
private def box12112_25_gram239_run0 : Option (Grid 12) := box12112_25_gram239_run0Rows.map Grid.ofRows
private theorem box12112_25_gram239_run0_eq : (box12112_25_gram238_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324251431054ba51baa187a8b5a7b5b263b372b832b532b432b1324251405154bab563b2635163b372753265327132513242107283b26381635382b3728632613250322130)) = box12112_25_gram239_run0 := by decide +kernel

private def box12112_25_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram239_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b13242514310))).map Grid.toRows)
private def box12112_25_gram239_run32 : Option (Grid 12) := box12112_25_gram239_run32Rows.map Grid.ofRows
private theorem box12112_25_gram239_run32_eq : (box12112_25_gram239_run0.bind (run row12112Orientation.signs 6 0xb1a4a154b432b13242514310)) = box12112_25_gram239_run32 := by decide +kernel

private theorem box12112_25_gram239_run : box12112_25_gram238_left.bind (run row12112Orientation.signs 38 0xb1a4a154b432b1324251431054ba51baa187a8b5a7b5b263b372b832b532b432b1324251405154bab563b2635163b372753265327132513242107283b26381635382b3728632613250322130) = box12112_25_gram239_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a4a154b432b1324251431054ba51baa187a8b5a7b5b263b372b832b532b432b1324251405154bab563b2635163b372753265327132513242107283b26381635382b3728632613250322130 box12112_25_gram239_run0_eq (box12112_25_gram239_run32_eq)

def box12112_25_gram239 : Tree 12 := .close 38 0xb1a4a154b432b1324251431054ba51baa187a8b5a7b5b263b372b832b532b432b1324251405154bab563b2635163b372753265327132513242107283b26381635382b3728632613250322130
private theorem box12112_25_gram239_checked : box12112_25_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram239_run (by decide +kernel)

private def box12112_25_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram238_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172653251ba9286b1a5a19472839183b563538293628632b5326532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram240_run0 : Option (Grid 12) := box12112_25_gram240_run0Rows.map Grid.ofRows
private theorem box12112_25_gram240_run0_eq : (box12112_25_gram238_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172653251ba9286b1a5a19472839183b563538293628632b5326532b1328132513292712130)) = box12112_25_gram240_run0 := by decide +kernel

private theorem box12112_25_gram240_run : box12112_25_gram238_right.bind (run row12112Orientation.signs 23 0xb1a5a194b563b3729172653251ba9286b1a5a19472839183b563538293628632b5326532b1328132513292712130) = box12112_25_gram240_run0 :=
  box12112_25_gram240_run0_eq

def box12112_25_gram240 : Tree 12 := .close 23 0xb1a5a194b563b3729172653251ba9286b1a5a19472839183b563538293628632b5326532b1328132513292712130
private theorem box12112_25_gram240_checked : box12112_25_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram240_run (by decide +kernel)

def box12112_25_gram238 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b2639286b376b1657683917286327132728353828652 2 3 (33465446947437) box12112_25_gram239 box12112_25_gram240
private theorem box12112_25_gram238_checked : box12112_25_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram238_run box12112_25_gram238_left_eq box12112_25_gram238_right_eq box12112_25_gram239_checked box12112_25_gram240_checked

def box12112_25_gram226 : Tree 12 := .split 3 0x756372636532 2 8 (-151885685685653) box12112_25_gram227 box12112_25_gram238
private theorem box12112_25_gram226_checked : box12112_25_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram226_run box12112_25_gram226_left_eq box12112_25_gram226_right_eq box12112_25_gram227_checked box12112_25_gram238_checked

private def box12112_25_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram225_right.bind (run row12112Orientation.signs 4 0x7285756365326132))).map Grid.toRows)
private def box12112_25_gram241_run0 : Option (Grid 12) := box12112_25_gram241_run0Rows.map Grid.ofRows
private theorem box12112_25_gram241_run0_eq : (box12112_25_gram225_right.bind (run row12112Orientation.signs 4 0x7285756365326132)) = box12112_25_gram241_run0 := by decide +kernel

private theorem box12112_25_gram241_run : box12112_25_gram225_right.bind (run row12112Orientation.signs 4 0x7285756365326132) = box12112_25_gram241_run0 :=
  box12112_25_gram241_run0_eq

private def box12112_25_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram241_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram241_left : Option (Grid 12) := box12112_25_gram241_leftRows.map Grid.ofRows
private theorem box12112_25_gram241_left_eq : splitChild? row12112Orientation.signs box12112_25_gram241_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram241_left := by decide +kernel

private def box12112_25_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram241_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram241_right : Option (Grid 12) := box12112_25_gram241_rightRows.map Grid.ofRows
private theorem box12112_25_gram241_right_eq : splitChild? row12112Orientation.signs box12112_25_gram241_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram241_right := by decide +kernel

private def box12112_25_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram241_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_25_gram242_run0 : Option (Grid 12) := box12112_25_gram242_run0Rows.map Grid.ofRows
private theorem box12112_25_gram242_run0_eq : (box12112_25_gram241_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_25_gram242_run0 := by decide +kernel

private theorem box12112_25_gram242_run : box12112_25_gram241_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_25_gram242_run0 :=
  box12112_25_gram242_run0_eq

private def box12112_25_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram242_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram242_left : Option (Grid 12) := box12112_25_gram242_leftRows.map Grid.ofRows
private theorem box12112_25_gram242_left_eq : splitChild? row12112Orientation.signs box12112_25_gram242_run0 0 0 2 3 (33465446947437) false = box12112_25_gram242_left := by decide +kernel

private def box12112_25_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram242_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram242_right : Option (Grid 12) := box12112_25_gram242_rightRows.map Grid.ofRows
private theorem box12112_25_gram242_right_eq : splitChild? row12112Orientation.signs box12112_25_gram242_run0 0 0 2 3 (33465446947437) true = box12112_25_gram242_right := by decide +kernel

private def box12112_25_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram242_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3767285763275324210b1657283865286322130))).map Grid.toRows)
private def box12112_25_gram243_run0 : Option (Grid 12) := box12112_25_gram243_run0Rows.map Grid.ofRows
private theorem box12112_25_gram243_run0_eq : (box12112_25_gram242_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3767285763275324210b1657283865286322130)) = box12112_25_gram243_run0 := by decide +kernel

private theorem box12112_25_gram243_run : box12112_25_gram242_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3767285763275324210b1657283865286322130) = box12112_25_gram243_run0 :=
  box12112_25_gram243_run0_eq

private def box12112_25_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram243_run0 0 0 3 6 (-9832174715745) false).map Grid.toRows)
private def box12112_25_gram243_left : Option (Grid 12) := box12112_25_gram243_leftRows.map Grid.ofRows
private theorem box12112_25_gram243_left_eq : splitChild? row12112Orientation.signs box12112_25_gram243_run0 0 0 3 6 (-9832174715745) false = box12112_25_gram243_left := by decide +kernel

private def box12112_25_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram243_run0 0 0 3 6 (-9832174715745) true).map Grid.toRows)
private def box12112_25_gram243_right : Option (Grid 12) := box12112_25_gram243_rightRows.map Grid.ofRows
private theorem box12112_25_gram243_right_eq : splitChild? row12112Orientation.signs box12112_25_gram243_run0 0 0 3 6 (-9832174715745) true = box12112_25_gram243_right := by decide +kernel

private def box12112_25_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram243_left.bind (run row12112Orientation.signs 8 0xb132a8b5b863b563b263b37265326132))).map Grid.toRows)
private def box12112_25_gram244_run0 : Option (Grid 12) := box12112_25_gram244_run0Rows.map Grid.ofRows
private theorem box12112_25_gram244_run0_eq : (box12112_25_gram243_left.bind (run row12112Orientation.signs 8 0xb132a8b5b863b563b263b37265326132)) = box12112_25_gram244_run0 := by decide +kernel

private theorem box12112_25_gram244_run : box12112_25_gram243_left.bind (run row12112Orientation.signs 8 0xb132a8b5b863b563b263b37265326132) = box12112_25_gram244_run0 :=
  box12112_25_gram244_run0_eq

private def box12112_25_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram244_run0 0 0 2 8 (-157556172109952) false).map Grid.toRows)
private def box12112_25_gram244_left : Option (Grid 12) := box12112_25_gram244_leftRows.map Grid.ofRows
private theorem box12112_25_gram244_left_eq : splitChild? row12112Orientation.signs box12112_25_gram244_run0 0 0 2 8 (-157556172109952) false = box12112_25_gram244_left := by decide +kernel

private def box12112_25_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram244_run0 0 0 2 8 (-157556172109952) true).map Grid.toRows)
private def box12112_25_gram244_right : Option (Grid 12) := box12112_25_gram244_rightRows.map Grid.ofRows
private theorem box12112_25_gram244_right_eq : splitChild? row12112Orientation.signs box12112_25_gram244_run0 0 0 2 8 (-157556172109952) true = box12112_25_gram244_right := by decide +kernel

private def box12112_25_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram244_left.bind (run row12112Orientation.signs 21 0xb1a5b13251bab1a5a194b563b2635163b372a1729172653271329286a285728575837283538286528632))).map Grid.toRows)
private def box12112_25_gram245_run0 : Option (Grid 12) := box12112_25_gram245_run0Rows.map Grid.ofRows
private theorem box12112_25_gram245_run0_eq : (box12112_25_gram244_left.bind (run row12112Orientation.signs 21 0xb1a5b13251bab1a5a194b563b2635163b372a1729172653271329286a285728575837283538286528632)) = box12112_25_gram245_run0 := by decide +kernel

private theorem box12112_25_gram245_run : box12112_25_gram244_left.bind (run row12112Orientation.signs 21 0xb1a5b13251bab1a5a194b563b2635163b372a1729172653271329286a285728575837283538286528632) = box12112_25_gram245_run0 :=
  box12112_25_gram245_run0_eq

def box12112_25_gram245 : Tree 12 := .close 21 0xb1a5b13251bab1a5a194b563b2635163b372a1729172653271329286a285728575837283538286528632
private theorem box12112_25_gram245_checked : box12112_25_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram245_run (by decide +kernel)

private def box12112_25_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram244_right.bind (run row12112Orientation.signs 13 0x31b6b1a5a194b563b1635163b372917265329286728353828632))).map Grid.toRows)
private def box12112_25_gram246_run0 : Option (Grid 12) := box12112_25_gram246_run0Rows.map Grid.ofRows
private theorem box12112_25_gram246_run0_eq : (box12112_25_gram244_right.bind (run row12112Orientation.signs 13 0x31b6b1a5a194b563b1635163b372917265329286728353828632)) = box12112_25_gram246_run0 := by decide +kernel

private theorem box12112_25_gram246_run : box12112_25_gram244_right.bind (run row12112Orientation.signs 13 0x31b6b1a5a194b563b1635163b372917265329286728353828632) = box12112_25_gram246_run0 :=
  box12112_25_gram246_run0_eq

def box12112_25_gram246 : Tree 12 := .close 13 0x31b6b1a5a194b563b1635163b372917265329286728353828632
private theorem box12112_25_gram246_checked : box12112_25_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram246_run (by decide +kernel)

def box12112_25_gram244 : Tree 12 := .split 8 0xb132a8b5b863b563b263b37265326132 2 8 (-157556172109952) box12112_25_gram245 box12112_25_gram246
private theorem box12112_25_gram244_checked : box12112_25_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram244_run box12112_25_gram244_left_eq box12112_25_gram244_right_eq box12112_25_gram245_checked box12112_25_gram246_checked

private def box12112_25_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram243_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b263b3729271b263b37272857563b263b3729172713292867683b26381635163b3725062865265326132))).map Grid.toRows)
private def box12112_25_gram247_run0 : Option (Grid 12) := box12112_25_gram247_run0Rows.map Grid.ofRows
private theorem box12112_25_gram247_run0_eq : (box12112_25_gram243_right.bind (run row12112Orientation.signs 32 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b263b3729271b263b37272857563b263b3729172713292867683b26381635163b3725062865265326132)) = box12112_25_gram247_run0 := by decide +kernel

private def box12112_25_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram247_run0.bind (run row12112Orientation.signs 23 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372))).map Grid.toRows)
private def box12112_25_gram247_run32 : Option (Grid 12) := box12112_25_gram247_run32Rows.map Grid.ofRows
private theorem box12112_25_gram247_run32_eq : (box12112_25_gram247_run0.bind (run row12112Orientation.signs 23 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372)) = box12112_25_gram247_run32 := by decide +kernel

private theorem box12112_25_gram247_run : box12112_25_gram243_right.bind (run row12112Orientation.signs 55 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b263b3729271b263b37272857563b263b3729172713292867683b26381635163b3725062865265326132) = box12112_25_gram247_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b263b3729271b263b37272857563b263b3729172713292867683b26381635163b3725062865265326132 box12112_25_gram247_run0_eq (box12112_25_gram247_run32_eq)

def box12112_25_gram247 : Tree 12 := .close 55 0x81966194917474b2b4327432743142314310429643b2b43264514251405154bab4324251431054bab563b263b372b43242514051431054bab563b263b372405154bab563b263b3729271b263b37272857563b263b3729172713292867683b26381635163b3725062865265326132
private theorem box12112_25_gram247_checked : box12112_25_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram243_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram247_run (by decide +kernel)

def box12112_25_gram243 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b3767285763275324210b1657283865286322130 3 6 (-9832174715745) box12112_25_gram244 box12112_25_gram247
private theorem box12112_25_gram243_checked : box12112_25_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram243_run box12112_25_gram243_left_eq box12112_25_gram243_right_eq box12112_25_gram244_checked box12112_25_gram247_checked

private def box12112_25_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram242_right.bind (run row12112Orientation.signs 32 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a1729362906275327132703284919271a251b3767285918393627632753271329271819692867285a19472839183538293628652815286327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_25_gram248_run0 : Option (Grid 12) := box12112_25_gram248_run0Rows.map Grid.ofRows
private theorem box12112_25_gram248_run0_eq : (box12112_25_gram242_right.bind (run row12112Orientation.signs 32 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a1729362906275327132703284919271a251b3767285918393627632753271329271819692867285a19472839183538293628652815286327532653281327132613251328032603292712130)) = box12112_25_gram248_run0 := by decide +kernel

private def box12112_25_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram248_run0.bind (run row12112Orientation.signs 32 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a17293629062753271327032))).map Grid.toRows)
private def box12112_25_gram248_run32 : Option (Grid 12) := box12112_25_gram248_run32Rows.map Grid.ofRows
private theorem box12112_25_gram248_run32_eq : (box12112_25_gram248_run0.bind (run row12112Orientation.signs 32 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a17293629062753271327032)) = box12112_25_gram248_run32 := by decide +kernel

private def box12112_25_gram248_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram248_run32.bind (run row12112Orientation.signs 10 0x619464324271432174ba439842639362b4327132))).map Grid.toRows)
private def box12112_25_gram248_run64 : Option (Grid 12) := box12112_25_gram248_run64Rows.map Grid.ofRows
private theorem box12112_25_gram248_run64_eq : (box12112_25_gram248_run32.bind (run row12112Orientation.signs 10 0x619464324271432174ba439842639362b4327132)) = box12112_25_gram248_run64 := by decide +kernel

private theorem box12112_25_gram248_run : box12112_25_gram242_right.bind (run row12112Orientation.signs 74 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a1729362906275327132703284919271a251b3767285918393627632753271329271819692867285a19472839183538293628652815286327532653281327132613251328032603292712130) = box12112_25_gram248_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a1729362906275327132703284919271a251b3767285918393627632753271329271819692867285a19472839183538293628652815286327532653281327132613251328032603292712130 box12112_25_gram248_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a17293629062753271327032 box12112_25_gram248_run32_eq (box12112_25_gram248_run64_eq))

def box12112_25_gram248 : Tree 12 := .close 74 0x619464324271432174ba439842639362b43271326481428192714361a7218490648043104210b3879783b263b372a17293628491408192719071a251b860728597839183b263b063a1729362906275327132703284919271a251b3767285918393627632753271329271819692867285a19472839183538293628652815286327532653281327132613251328032603292712130
private theorem box12112_25_gram248_checked : box12112_25_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram242_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram248_run (by decide +kernel)

def box12112_25_gram242 : Tree 12 := .split 4 0x7285753272835082 2 3 (33465446947437) box12112_25_gram243 box12112_25_gram248
private theorem box12112_25_gram242_checked : box12112_25_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram242_run box12112_25_gram242_left_eq box12112_25_gram242_right_eq box12112_25_gram243_checked box12112_25_gram248_checked

private def box12112_25_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram241_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b276b16581638632763272838652))).map Grid.toRows)
private def box12112_25_gram249_run0 : Option (Grid 12) := box12112_25_gram249_run0Rows.map Grid.ofRows
private theorem box12112_25_gram249_run0_eq : (box12112_25_gram241_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b276b16581638632763272838652)) = box12112_25_gram249_run0 := by decide +kernel

private theorem box12112_25_gram249_run : box12112_25_gram241_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b276b16581638632763272838652) = box12112_25_gram249_run0 :=
  box12112_25_gram249_run0_eq

private def box12112_25_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram249_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram249_left : Option (Grid 12) := box12112_25_gram249_leftRows.map Grid.ofRows
private theorem box12112_25_gram249_left_eq : splitChild? row12112Orientation.signs box12112_25_gram249_run0 0 0 2 3 (33465446947437) false = box12112_25_gram249_left := by decide +kernel

private def box12112_25_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram249_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram249_right : Option (Grid 12) := box12112_25_gram249_rightRows.map Grid.ofRows
private theorem box12112_25_gram249_right_eq : splitChild? row12112Orientation.signs box12112_25_gram249_run0 0 0 2 3 (33465446947437) true = box12112_25_gram249_right := by decide +kernel

private def box12112_25_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram249_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b2635382b37281322130))).map Grid.toRows)
private def box12112_25_gram250_run0 : Option (Grid 12) := box12112_25_gram250_run0Rows.map Grid.ofRows
private theorem box12112_25_gram250_run0_eq : (box12112_25_gram249_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b2635382b37281322130)) = box12112_25_gram250_run0 := by decide +kernel

private theorem box12112_25_gram250_run : box12112_25_gram249_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b2635382b37281322130) = box12112_25_gram250_run0 :=
  box12112_25_gram250_run0_eq

def box12112_25_gram250 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b13271327283b2635382b37281322130
private theorem box12112_25_gram250_checked : box12112_25_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram250_run (by decide +kernel)

private def box12112_25_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram249_right.bind (run row12112Orientation.signs 14 0xb1a5a194b56391726532b13271325132928672835382b37286322130))).map Grid.toRows)
private def box12112_25_gram251_run0 : Option (Grid 12) := box12112_25_gram251_run0Rows.map Grid.ofRows
private theorem box12112_25_gram251_run0_eq : (box12112_25_gram249_right.bind (run row12112Orientation.signs 14 0xb1a5a194b56391726532b13271325132928672835382b37286322130)) = box12112_25_gram251_run0 := by decide +kernel

private theorem box12112_25_gram251_run : box12112_25_gram249_right.bind (run row12112Orientation.signs 14 0xb1a5a194b56391726532b13271325132928672835382b37286322130) = box12112_25_gram251_run0 :=
  box12112_25_gram251_run0_eq

def box12112_25_gram251 : Tree 12 := .close 14 0xb1a5a194b56391726532b13271325132928672835382b37286322130
private theorem box12112_25_gram251_checked : box12112_25_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram251_run (by decide +kernel)

def box12112_25_gram249 : Tree 12 := .split 11 0xb263b372b263b372b276b16581638632763272838652 2 3 (33465446947437) box12112_25_gram250 box12112_25_gram251
private theorem box12112_25_gram249_checked : box12112_25_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram249_run box12112_25_gram249_left_eq box12112_25_gram249_right_eq box12112_25_gram250_checked box12112_25_gram251_checked

def box12112_25_gram241 : Tree 12 := .split 4 0x7285756365326132 2 8 (-151885685685653) box12112_25_gram242 box12112_25_gram249
private theorem box12112_25_gram241_checked : box12112_25_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram241_run box12112_25_gram241_left_eq box12112_25_gram241_right_eq box12112_25_gram242_checked box12112_25_gram249_checked

def box12112_25_gram225 : Tree 12 := .split 3 0x763272832130 3 6 (-15735491598025) box12112_25_gram226 box12112_25_gram241
private theorem box12112_25_gram225_checked : box12112_25_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram225_run box12112_25_gram225_left_eq box12112_25_gram225_right_eq box12112_25_gram226_checked box12112_25_gram241_checked

private def box12112_25_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram224_right.bind (run row12112Orientation.signs 8 0x92717532752172837263863251322130))).map Grid.toRows)
private def box12112_25_gram252_run0 : Option (Grid 12) := box12112_25_gram252_run0Rows.map Grid.ofRows
private theorem box12112_25_gram252_run0_eq : (box12112_25_gram224_right.bind (run row12112Orientation.signs 8 0x92717532752172837263863251322130)) = box12112_25_gram252_run0 := by decide +kernel

private theorem box12112_25_gram252_run : box12112_25_gram224_right.bind (run row12112Orientation.signs 8 0x92717532752172837263863251322130) = box12112_25_gram252_run0 :=
  box12112_25_gram252_run0_eq

private def box12112_25_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram252_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram252_left : Option (Grid 12) := box12112_25_gram252_leftRows.map Grid.ofRows
private theorem box12112_25_gram252_left_eq : splitChild? row12112Orientation.signs box12112_25_gram252_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram252_left := by decide +kernel

private def box12112_25_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram252_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram252_right : Option (Grid 12) := box12112_25_gram252_rightRows.map Grid.ofRows
private theorem box12112_25_gram252_right_eq : splitChild? row12112Orientation.signs box12112_25_gram252_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram252_right := by decide +kernel

private def box12112_25_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132))).map Grid.toRows)
private def box12112_25_gram253_run0 : Option (Grid 12) := box12112_25_gram253_run0Rows.map Grid.ofRows
private theorem box12112_25_gram253_run0_eq : (box12112_25_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132)) = box12112_25_gram253_run0 := by decide +kernel

private theorem box12112_25_gram253_run : box12112_25_gram252_left.bind (run row12112Orientation.signs 4 0x8673936286326132) = box12112_25_gram253_run0 :=
  box12112_25_gram253_run0_eq

private def box12112_25_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram253_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram253_left : Option (Grid 12) := box12112_25_gram253_leftRows.map Grid.ofRows
private theorem box12112_25_gram253_left_eq : splitChild? row12112Orientation.signs box12112_25_gram253_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram253_left := by decide +kernel

private def box12112_25_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram253_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram253_right : Option (Grid 12) := box12112_25_gram253_rightRows.map Grid.ofRows
private theorem box12112_25_gram253_right_eq : splitChild? row12112Orientation.signs box12112_25_gram253_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram253_right := by decide +kernel

private def box12112_25_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_25_gram254_run0 : Option (Grid 12) := box12112_25_gram254_run0Rows.map Grid.ofRows
private theorem box12112_25_gram254_run0_eq : (box12112_25_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_25_gram254_run0 := by decide +kernel

private theorem box12112_25_gram254_run : box12112_25_gram253_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_25_gram254_run0 :=
  box12112_25_gram254_run0_eq

def box12112_25_gram254 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_25_gram254_checked : box12112_25_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram254_run (by decide +kernel)

private def box12112_25_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram253_right.bind (run row12112Orientation.signs 9 0x728591839362753271329271928672858132))).map Grid.toRows)
private def box12112_25_gram255_run0 : Option (Grid 12) := box12112_25_gram255_run0Rows.map Grid.ofRows
private theorem box12112_25_gram255_run0_eq : (box12112_25_gram253_right.bind (run row12112Orientation.signs 9 0x728591839362753271329271928672858132)) = box12112_25_gram255_run0 := by decide +kernel

private theorem box12112_25_gram255_run : box12112_25_gram253_right.bind (run row12112Orientation.signs 9 0x728591839362753271329271928672858132) = box12112_25_gram255_run0 :=
  box12112_25_gram255_run0_eq

private def box12112_25_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram255_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram255_left : Option (Grid 12) := box12112_25_gram255_leftRows.map Grid.ofRows
private theorem box12112_25_gram255_left_eq : splitChild? row12112Orientation.signs box12112_25_gram255_run0 0 0 2 3 (46126372140155) false = box12112_25_gram255_left := by decide +kernel

private def box12112_25_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram255_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram255_right : Option (Grid 12) := box12112_25_gram255_rightRows.map Grid.ofRows
private theorem box12112_25_gram255_right_eq : splitChild? row12112Orientation.signs box12112_25_gram255_run0 0 0 2 3 (46126372140155) true = box12112_25_gram255_right := by decide +kernel

private def box12112_25_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram255_left.bind (run row12112Orientation.signs 25 0x6194648186906480908680525032849190718196918370639362906250628652815276326532813271326132603292712130))).map Grid.toRows)
private def box12112_25_gram256_run0 : Option (Grid 12) := box12112_25_gram256_run0Rows.map Grid.ofRows
private theorem box12112_25_gram256_run0_eq : (box12112_25_gram255_left.bind (run row12112Orientation.signs 25 0x6194648186906480908680525032849190718196918370639362906250628652815276326532813271326132603292712130)) = box12112_25_gram256_run0 := by decide +kernel

private theorem box12112_25_gram256_run : box12112_25_gram255_left.bind (run row12112Orientation.signs 25 0x6194648186906480908680525032849190718196918370639362906250628652815276326532813271326132603292712130) = box12112_25_gram256_run0 :=
  box12112_25_gram256_run0_eq

def box12112_25_gram256 : Tree 12 := .close 25 0x6194648186906480908680525032849190718196918370639362906250628652815276326532813271326132603292712130
private theorem box12112_25_gram256_checked : box12112_25_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram256_run (by decide +kernel)

private def box12112_25_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram255_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_25_gram257_run0 : Option (Grid 12) := box12112_25_gram257_run0Rows.map Grid.ofRows
private theorem box12112_25_gram257_run0_eq : (box12112_25_gram255_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_25_gram257_run0 := by decide +kernel

private theorem box12112_25_gram257_run : box12112_25_gram255_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_25_gram257_run0 :=
  box12112_25_gram257_run0_eq

def box12112_25_gram257 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_25_gram257_checked : box12112_25_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram257_run (by decide +kernel)

def box12112_25_gram255 : Tree 12 := .split 9 0x728591839362753271329271928672858132 2 3 (46126372140155) box12112_25_gram256 box12112_25_gram257
private theorem box12112_25_gram255_checked : box12112_25_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram255_run box12112_25_gram255_left_eq box12112_25_gram255_right_eq box12112_25_gram256_checked box12112_25_gram257_checked

def box12112_25_gram253 : Tree 12 := .split 4 0x8673936286326132 2 8 (-151885685685653) box12112_25_gram254 box12112_25_gram255
private theorem box12112_25_gram253_checked : box12112_25_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram252_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram253_run box12112_25_gram253_left_eq box12112_25_gram253_right_eq box12112_25_gram254_checked box12112_25_gram255_checked

private def box12112_25_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram252_right.bind (run row12112Orientation.signs 4 0x8673936265326132))).map Grid.toRows)
private def box12112_25_gram258_run0 : Option (Grid 12) := box12112_25_gram258_run0Rows.map Grid.ofRows
private theorem box12112_25_gram258_run0_eq : (box12112_25_gram252_right.bind (run row12112Orientation.signs 4 0x8673936265326132)) = box12112_25_gram258_run0 := by decide +kernel

private theorem box12112_25_gram258_run : box12112_25_gram252_right.bind (run row12112Orientation.signs 4 0x8673936265326132) = box12112_25_gram258_run0 :=
  box12112_25_gram258_run0_eq

private def box12112_25_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram258_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram258_left : Option (Grid 12) := box12112_25_gram258_leftRows.map Grid.ofRows
private theorem box12112_25_gram258_left_eq : splitChild? row12112Orientation.signs box12112_25_gram258_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram258_left := by decide +kernel

private def box12112_25_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram258_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram258_right : Option (Grid 12) := box12112_25_gram258_rightRows.map Grid.ofRows
private theorem box12112_25_gram258_right_eq : splitChild? row12112Orientation.signs box12112_25_gram258_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram258_right := by decide +kernel

private def box12112_25_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram258_left.bind (run row12112Orientation.signs 12 0x619881968692927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_25_gram259_run0 : Option (Grid 12) := box12112_25_gram259_run0Rows.map Grid.ofRows
private theorem box12112_25_gram259_run0_eq : (box12112_25_gram258_left.bind (run row12112Orientation.signs 12 0x619881968692927192867285728391837183815286328132)) = box12112_25_gram259_run0 := by decide +kernel

private theorem box12112_25_gram259_run : box12112_25_gram258_left.bind (run row12112Orientation.signs 12 0x619881968692927192867285728391837183815286328132) = box12112_25_gram259_run0 :=
  box12112_25_gram259_run0_eq

def box12112_25_gram259 : Tree 12 := .close 12 0x619881968692927192867285728391837183815286328132
private theorem box12112_25_gram259_checked : box12112_25_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram258_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram259_run (by decide +kernel)

private def box12112_25_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram258_right.bind (run row12112Orientation.signs 2 0x92868652))).map Grid.toRows)
private def box12112_25_gram260_run0 : Option (Grid 12) := box12112_25_gram260_run0Rows.map Grid.ofRows
private theorem box12112_25_gram260_run0_eq : (box12112_25_gram258_right.bind (run row12112Orientation.signs 2 0x92868652)) = box12112_25_gram260_run0 := by decide +kernel

private theorem box12112_25_gram260_run : box12112_25_gram258_right.bind (run row12112Orientation.signs 2 0x92868652) = box12112_25_gram260_run0 :=
  box12112_25_gram260_run0_eq

private def box12112_25_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram260_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram260_left : Option (Grid 12) := box12112_25_gram260_leftRows.map Grid.ofRows
private theorem box12112_25_gram260_left_eq : splitChild? row12112Orientation.signs box12112_25_gram260_run0 0 0 2 3 (46126372140155) false = box12112_25_gram260_left := by decide +kernel

private def box12112_25_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram260_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram260_right : Option (Grid 12) := box12112_25_gram260_rightRows.map Grid.ofRows
private theorem box12112_25_gram260_right_eq : splitChild? row12112Orientation.signs box12112_25_gram260_run0 0 0 2 3 (46126372140155) true = box12112_25_gram260_right := by decide +kernel

private def box12112_25_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram260_left.bind (run row12112Orientation.signs 26 0x61946481849064804081849181969183936290629271907192869183706390628652815276326532813271326132513260322130))).map Grid.toRows)
private def box12112_25_gram261_run0 : Option (Grid 12) := box12112_25_gram261_run0Rows.map Grid.ofRows
private theorem box12112_25_gram261_run0_eq : (box12112_25_gram260_left.bind (run row12112Orientation.signs 26 0x61946481849064804081849181969183936290629271907192869183706390628652815276326532813271326132513260322130)) = box12112_25_gram261_run0 := by decide +kernel

private theorem box12112_25_gram261_run : box12112_25_gram260_left.bind (run row12112Orientation.signs 26 0x61946481849064804081849181969183936290629271907192869183706390628652815276326532813271326132513260322130) = box12112_25_gram261_run0 :=
  box12112_25_gram261_run0_eq

def box12112_25_gram261 : Tree 12 := .close 26 0x61946481849064804081849181969183936290629271907192869183706390628652815276326532813271326132513260322130
private theorem box12112_25_gram261_checked : box12112_25_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram261_run (by decide +kernel)

private def box12112_25_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram260_right.bind (run row12112Orientation.signs 14 0x81968691619881969183936286528152863265328132613292712130))).map Grid.toRows)
private def box12112_25_gram262_run0 : Option (Grid 12) := box12112_25_gram262_run0Rows.map Grid.ofRows
private theorem box12112_25_gram262_run0_eq : (box12112_25_gram260_right.bind (run row12112Orientation.signs 14 0x81968691619881969183936286528152863265328132613292712130)) = box12112_25_gram262_run0 := by decide +kernel

private theorem box12112_25_gram262_run : box12112_25_gram260_right.bind (run row12112Orientation.signs 14 0x81968691619881969183936286528152863265328132613292712130) = box12112_25_gram262_run0 :=
  box12112_25_gram262_run0_eq

def box12112_25_gram262 : Tree 12 := .close 14 0x81968691619881969183936286528152863265328132613292712130
private theorem box12112_25_gram262_checked : box12112_25_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram262_run (by decide +kernel)

def box12112_25_gram260 : Tree 12 := .split 2 0x92868652 2 3 (46126372140155) box12112_25_gram261 box12112_25_gram262
private theorem box12112_25_gram260_checked : box12112_25_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram260_run box12112_25_gram260_left_eq box12112_25_gram260_right_eq box12112_25_gram261_checked box12112_25_gram262_checked

def box12112_25_gram258 : Tree 12 := .split 4 0x8673936265326132 2 8 (-151885685685653) box12112_25_gram259 box12112_25_gram260
private theorem box12112_25_gram258_checked : box12112_25_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram252_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram258_run box12112_25_gram258_left_eq box12112_25_gram258_right_eq box12112_25_gram259_checked box12112_25_gram260_checked

def box12112_25_gram252 : Tree 12 := .split 8 0x92717532752172837263863251322130 3 6 (-15735491598025) box12112_25_gram253 box12112_25_gram258
private theorem box12112_25_gram252_checked : box12112_25_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram252_run box12112_25_gram252_left_eq box12112_25_gram252_right_eq box12112_25_gram253_checked box12112_25_gram258_checked

def box12112_25_gram224 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram225 box12112_25_gram252
theorem box12112_25_gram224_checked : box12112_25_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram224_run box12112_25_gram224_left_eq box12112_25_gram224_right_eq box12112_25_gram225_checked box12112_25_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

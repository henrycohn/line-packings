module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram297_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_13_gram298_run0 : Option (Grid 12) := box12112_13_gram298_run0Rows.map Grid.ofRows
private theorem box12112_13_gram298_run0_eq : (box12112_13_gram297_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_13_gram298_run0 := by decide +kernel

private theorem box12112_13_gram298_run : box12112_13_gram297_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_13_gram298_run0 :=
  box12112_13_gram298_run0_eq

private def box12112_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram298_run0 0 0 3 6 (-9263717389197) false).map Grid.toRows)
private def box12112_13_gram298_left : Option (Grid 12) := box12112_13_gram298_leftRows.map Grid.ofRows
private theorem box12112_13_gram298_left_eq : splitChild? row12112Orientation.signs box12112_13_gram298_run0 0 0 3 6 (-9263717389197) false = box12112_13_gram298_left := by decide +kernel

private def box12112_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram298_run0 0 0 3 6 (-9263717389197) true).map Grid.toRows)
private def box12112_13_gram298_right : Option (Grid 12) := box12112_13_gram298_rightRows.map Grid.ofRows
private theorem box12112_13_gram298_right_eq : splitChild? row12112Orientation.signs box12112_13_gram298_run0 0 0 3 6 (-9263717389197) true = box12112_13_gram298_right := by decide +kernel

private def box12112_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram298_left.bind (run row12112Orientation.signs 8 0x51835386768382637263816386326132))).map Grid.toRows)
private def box12112_13_gram299_run0 : Option (Grid 12) := box12112_13_gram299_run0Rows.map Grid.ofRows
private theorem box12112_13_gram299_run0_eq : (box12112_13_gram298_left.bind (run row12112Orientation.signs 8 0x51835386768382637263816386326132)) = box12112_13_gram299_run0 := by decide +kernel

private theorem box12112_13_gram299_run : box12112_13_gram298_left.bind (run row12112Orientation.signs 8 0x51835386768382637263816386326132) = box12112_13_gram299_run0 :=
  box12112_13_gram299_run0_eq

private def box12112_13_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram299_run0 0 0 2 8 (-90666614639882) false).map Grid.toRows)
private def box12112_13_gram299_left : Option (Grid 12) := box12112_13_gram299_leftRows.map Grid.ofRows
private theorem box12112_13_gram299_left_eq : splitChild? row12112Orientation.signs box12112_13_gram299_run0 0 0 2 8 (-90666614639882) false = box12112_13_gram299_left := by decide +kernel

private def box12112_13_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram299_run0 0 0 2 8 (-90666614639882) true).map Grid.toRows)
private def box12112_13_gram299_right : Option (Grid 12) := box12112_13_gram299_rightRows.map Grid.ofRows
private theorem box12112_13_gram299_right_eq : splitChild? row12112Orientation.signs box12112_13_gram299_run0 0 0 2 8 (-90666614639882) true = box12112_13_gram299_right := by decide +kernel

private def box12112_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram299_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a152b8326532b132813251322130a2b832b8b387b873b2635163b832b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283))).map Grid.toRows)
private def box12112_13_gram300_run0 : Option (Grid 12) := box12112_13_gram300_run0Rows.map Grid.ofRows
private theorem box12112_13_gram300_run0_eq : (box12112_13_gram299_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a152b8326532b132813251322130a2b832b8b387b873b2635163b832b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283)) = box12112_13_gram300_run0 := by decide +kernel

private def box12112_13_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram300_run0.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b1a5b873b563a152b8326532b132))).map Grid.toRows)
private def box12112_13_gram300_run32 : Option (Grid 12) := box12112_13_gram300_run32Rows.map Grid.ofRows
private theorem box12112_13_gram300_run32_eq : (box12112_13_gram300_run0.bind (run row12112Orientation.signs 10 0x51baa1b8a8b5b1a5b873b563a152b8326532b132)) = box12112_13_gram300_run32 := by decide +kernel

private theorem box12112_13_gram300_run : box12112_13_gram299_left.bind (run row12112Orientation.signs 42 0x51baa1b8a8b5b1a5b873b563a152b8326532b132813251322130a2b832b8b387b873b2635163b832b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283) = box12112_13_gram300_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51baa1b8a8b5b1a5b873b563a152b8326532b132813251322130a2b832b8b387b873b2635163b832b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283 box12112_13_gram300_run0_eq (box12112_13_gram300_run32_eq)

def box12112_13_gram300 : Tree 12 := .close 42 0x51baa1b8a8b5b1a5b873b563a152b8326532b132813251322130a2b832b8b387b873b2635163b832b387a8b5b873b563b263b832b387b873b863b263b387b873b863b387b873b863b372b173b263b372b2767283
private theorem box12112_13_gram300_checked : box12112_13_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram299_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram300_run (by decide +kernel)

private def box12112_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram299_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_13_gram301_run0 : Option (Grid 12) := box12112_13_gram301_run0Rows.map Grid.ofRows
private theorem box12112_13_gram301_run0_eq : (box12112_13_gram299_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_13_gram301_run0 := by decide +kernel

private theorem box12112_13_gram301_run : box12112_13_gram299_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_13_gram301_run0 :=
  box12112_13_gram301_run0_eq

def box12112_13_gram301 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_13_gram301_checked : box12112_13_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram299_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram301_run (by decide +kernel)

def box12112_13_gram299 : Tree 12 := .split 8 0x51835386768382637263816386326132 2 8 (-90666614639882) box12112_13_gram300 box12112_13_gram301
private theorem box12112_13_gram299_checked : box12112_13_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram299_run box12112_13_gram299_left_eq box12112_13_gram299_right_eq box12112_13_gram300_checked box12112_13_gram301_checked

private def box12112_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram298_right.bind (run row12112Orientation.signs 32 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b832653281326132a3b7b3875386a086a8b5b873b863b563b263826381638063a6536082a05265322130b387b873b863538632865086b3767683863251628652653261326032))).map Grid.toRows)
private def box12112_13_gram302_run0 : Option (Grid 12) := box12112_13_gram302_run0Rows.map Grid.ofRows
private theorem box12112_13_gram302_run0_eq : (box12112_13_gram298_right.bind (run row12112Orientation.signs 32 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b832653281326132a3b7b3875386a086a8b5b873b863b563b263826381638063a6536082a05265322130b387b873b863538632865086b3767683863251628652653261326032)) = box12112_13_gram302_run0 := by decide +kernel

private def box12112_13_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram302_run0.bind (run row12112Orientation.signs 26 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b83265328132))).map Grid.toRows)
private def box12112_13_gram302_run32 : Option (Grid 12) := box12112_13_gram302_run32Rows.map Grid.ofRows
private theorem box12112_13_gram302_run32_eq : (box12112_13_gram302_run0.bind (run row12112Orientation.signs 26 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b83265328132)) = box12112_13_gram302_run32 := by decide +kernel

private theorem box12112_13_gram302_run : box12112_13_gram298_right.bind (run row12112Orientation.signs 58 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b832653281326132a3b7b3875386a086a8b5b873b863b563b263826381638063a6536082a05265322130b387b873b863538632865086b3767683863251628652653261326032) = box12112_13_gram302_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b832653281326132a3b7b3875386a086a8b5b873b863b563b263826381638063a6536082a05265322130b387b873b863538632865086b3767683863251628652653261326032 box12112_13_gram302_run0_eq (box12112_13_gram302_run32_eq)

def box12112_13_gram302 : Tree 12 := .close 58 0x21a55132a231a1802130a3b8a0b832b7b387a186a8b5a3b57283b873b563b263726381635163b0638063a6536082b832653281326132a3b7b3875386a086a8b5b873b863b563b263826381638063a6536082a05265322130b387b873b863538632865086b3767683863251628652653261326032
private theorem box12112_13_gram302_checked : box12112_13_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram302_run (by decide +kernel)

def box12112_13_gram298 : Tree 12 := .split 3 0x865265322130 3 6 (-9263717389197) box12112_13_gram299 box12112_13_gram302
theorem box12112_13_gram298_checked : box12112_13_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram297_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram298_run box12112_13_gram298_left_eq box12112_13_gram298_right_eq box12112_13_gram299_checked box12112_13_gram302_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

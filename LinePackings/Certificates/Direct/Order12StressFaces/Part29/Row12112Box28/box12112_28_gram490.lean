module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram489_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_28_gram490_run0 : Option (Grid 12) := box12112_28_gram490_run0Rows.map Grid.ofRows
private theorem box12112_28_gram490_run0_eq : (box12112_28_gram489_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_28_gram490_run0 := by decide +kernel

private theorem box12112_28_gram490_run : box12112_28_gram489_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_28_gram490_run0 :=
  box12112_28_gram490_run0_eq

private def box12112_28_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram490_run0 0 0 3 6 (-2567969841817) false).map Grid.toRows)
private def box12112_28_gram490_left : Option (Grid 12) := box12112_28_gram490_leftRows.map Grid.ofRows
private theorem box12112_28_gram490_left_eq : splitChild? row12112Orientation.signs box12112_28_gram490_run0 0 0 3 6 (-2567969841817) false = box12112_28_gram490_left := by decide +kernel

private def box12112_28_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram490_run0 0 0 3 6 (-2567969841817) true).map Grid.toRows)
private def box12112_28_gram490_right : Option (Grid 12) := box12112_28_gram490_rightRows.map Grid.ofRows
private theorem box12112_28_gram490_right_eq : splitChild? row12112Orientation.signs box12112_28_gram490_run0 0 0 3 6 (-2567969841817) true = box12112_28_gram490_right := by decide +kernel

private def box12112_28_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram490_left.bind (run row12112Orientation.signs 3 0x726361326032))).map Grid.toRows)
private def box12112_28_gram491_run0 : Option (Grid 12) := box12112_28_gram491_run0Rows.map Grid.ofRows
private theorem box12112_28_gram491_run0_eq : (box12112_28_gram490_left.bind (run row12112Orientation.signs 3 0x726361326032)) = box12112_28_gram491_run0 := by decide +kernel

private theorem box12112_28_gram491_run : box12112_28_gram490_left.bind (run row12112Orientation.signs 3 0x726361326032) = box12112_28_gram491_run0 :=
  box12112_28_gram491_run0_eq

private def box12112_28_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram491_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram491_left : Option (Grid 12) := box12112_28_gram491_leftRows.map Grid.ofRows
private theorem box12112_28_gram491_left_eq : splitChild? row12112Orientation.signs box12112_28_gram491_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram491_left := by decide +kernel

private def box12112_28_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram491_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram491_right : Option (Grid 12) := box12112_28_gram491_rightRows.map Grid.ofRows
private theorem box12112_28_gram491_right_eq : splitChild? row12112Orientation.signs box12112_28_gram491_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram491_right := by decide +kernel

private theorem box12112_28_gram492_run : box12112_28_gram491_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram491_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram491_left

private def box12112_28_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram491_left 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram492_left : Option (Grid 12) := box12112_28_gram492_leftRows.map Grid.ofRows
private theorem box12112_28_gram492_left_eq : splitChild? row12112Orientation.signs box12112_28_gram491_left 0 0 2 3 (44589032599919) false = box12112_28_gram492_left := by decide +kernel

private def box12112_28_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram491_left 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram492_right : Option (Grid 12) := box12112_28_gram492_rightRows.map Grid.ofRows
private theorem box12112_28_gram492_right_eq : splitChild? row12112Orientation.signs box12112_28_gram491_left 0 0 2 3 (44589032599919) true = box12112_28_gram492_right := by decide +kernel

private def box12112_28_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram492_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310b387549695865386a265b873b2635163b832653251324031b3875386b873b83265324381b263b3728132b276b16576837283b263816351635162863261322130))).map Grid.toRows)
private def box12112_28_gram493_run0 : Option (Grid 12) := box12112_28_gram493_run0Rows.map Grid.ofRows
private theorem box12112_28_gram493_run0_eq : (box12112_28_gram492_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310b387549695865386a265b873b2635163b832653251324031b3875386b873b83265324381b263b3728132b276b16576837283b263816351635162863261322130)) = box12112_28_gram493_run0 := by decide +kernel

private def box12112_28_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram493_run0.bind (run row12112Orientation.signs 31 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310))).map Grid.toRows)
private def box12112_28_gram493_run32 : Option (Grid 12) := box12112_28_gram493_run32Rows.map Grid.ofRows
private theorem box12112_28_gram493_run32_eq : (box12112_28_gram493_run0.bind (run row12112Orientation.signs 31 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310)) = box12112_28_gram493_run32 := by decide +kernel

private theorem box12112_28_gram493_run : box12112_28_gram492_left.bind (run row12112Orientation.signs 63 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310b387549695865386a265b873b2635163b832653251324031b3875386b873b83265324381b263b3728132b276b16576837283b263816351635162863261322130) = box12112_28_gram493_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310b387549695865386a265b873b2635163b832653251324031b3875386b873b83265324381b263b3728132b276b16576837283b263816351635162863261322130 box12112_28_gram493_run0_eq (box12112_28_gram493_run32_eq)

def box12112_28_gram493 : Tree 12 := .close 63 0x51baa1b8a187a8b5b1a4b873b563a182b8326532b432b13251324251431054baa7b8a2b8b3875386a8b5b873b563b263b8326532b4325132425140314310b387549695865386a265b873b2635163b832653251324031b3875386b873b83265324381b263b3728132b276b16576837283b263816351635162863261322130
private theorem box12112_28_gram493_checked : box12112_28_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram492_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram493_run (by decide +kernel)

private def box12112_28_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram492_right.bind (run row12112Orientation.signs 10 0xb376b16576837283816351628632613251322130))).map Grid.toRows)
private def box12112_28_gram494_run0 : Option (Grid 12) := box12112_28_gram494_run0Rows.map Grid.ofRows
private theorem box12112_28_gram494_run0_eq : (box12112_28_gram492_right.bind (run row12112Orientation.signs 10 0xb376b16576837283816351628632613251322130)) = box12112_28_gram494_run0 := by decide +kernel

private theorem box12112_28_gram494_run : box12112_28_gram492_right.bind (run row12112Orientation.signs 10 0xb376b16576837283816351628632613251322130) = box12112_28_gram494_run0 :=
  box12112_28_gram494_run0_eq

private def box12112_28_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram494_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram494_left : Option (Grid 12) := box12112_28_gram494_leftRows.map Grid.ofRows
private theorem box12112_28_gram494_left_eq : splitChild? row12112Orientation.signs box12112_28_gram494_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram494_left := by decide +kernel

private def box12112_28_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram494_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram494_right : Option (Grid 12) := box12112_28_gram494_rightRows.map Grid.ofRows
private theorem box12112_28_gram494_right_eq : splitChild? row12112Orientation.signs box12112_28_gram494_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram494_right := by decide +kernel

private def box12112_28_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram494_left.bind (run row12112Orientation.signs 19 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263))).map Grid.toRows)
private def box12112_28_gram495_run0 : Option (Grid 12) := box12112_28_gram495_run0Rows.map Grid.ofRows
private theorem box12112_28_gram495_run0_eq : (box12112_28_gram494_left.bind (run row12112Orientation.signs 19 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263)) = box12112_28_gram495_run0 := by decide +kernel

private theorem box12112_28_gram495_run : box12112_28_gram494_left.bind (run row12112Orientation.signs 19 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263) = box12112_28_gram495_run0 :=
  box12112_28_gram495_run0_eq

private def box12112_28_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram495_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram495_left : Option (Grid 12) := box12112_28_gram495_leftRows.map Grid.ofRows
private theorem box12112_28_gram495_left_eq : splitChild? row12112Orientation.signs box12112_28_gram495_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram495_left := by decide +kernel

private def box12112_28_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram495_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram495_right : Option (Grid 12) := box12112_28_gram495_rightRows.map Grid.ofRows
private theorem box12112_28_gram495_right_eq : splitChild? row12112Orientation.signs box12112_28_gram495_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram495_right := by decide +kernel

private def box12112_28_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram495_left.bind (run row12112Orientation.signs 12 0xb263a285a8b5b873b563b372b832b263b372653272835382))).map Grid.toRows)
private def box12112_28_gram496_run0 : Option (Grid 12) := box12112_28_gram496_run0Rows.map Grid.ofRows
private theorem box12112_28_gram496_run0_eq : (box12112_28_gram495_left.bind (run row12112Orientation.signs 12 0xb263a285a8b5b873b563b372b832b263b372653272835382)) = box12112_28_gram496_run0 := by decide +kernel

private theorem box12112_28_gram496_run : box12112_28_gram495_left.bind (run row12112Orientation.signs 12 0xb263a285a8b5b873b563b372b832b263b372653272835382) = box12112_28_gram496_run0 :=
  box12112_28_gram496_run0_eq

private def box12112_28_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram496_run0 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram496_left : Option (Grid 12) := box12112_28_gram496_leftRows.map Grid.ofRows
private theorem box12112_28_gram496_left_eq : splitChild? row12112Orientation.signs box12112_28_gram496_run0 0 0 2 3 (52494367770524) false = box12112_28_gram496_left := by decide +kernel

private def box12112_28_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram496_run0 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram496_right : Option (Grid 12) := box12112_28_gram496_rightRows.map Grid.ofRows
private theorem box12112_28_gram496_right_eq : splitChild? row12112Orientation.signs box12112_28_gram496_run0 0 0 2 3 (52494367770524) true = box12112_28_gram496_right := by decide +kernel

private def box12112_28_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram496_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130))).map Grid.toRows)
private def box12112_28_gram497_run0 : Option (Grid 12) := box12112_28_gram497_run0Rows.map Grid.ofRows
private theorem box12112_28_gram497_run0_eq : (box12112_28_gram496_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130)) = box12112_28_gram497_run0 := by decide +kernel

private theorem box12112_28_gram497_run : box12112_28_gram496_left.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130) = box12112_28_gram497_run0 :=
  box12112_28_gram497_run0_eq

def box12112_28_gram497 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5b873b56353825182b372a152b8326532b132813251322130
private theorem box12112_28_gram497_checked : box12112_28_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram497_run (by decide +kernel)

private def box12112_28_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram496_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130))).map Grid.toRows)
private def box12112_28_gram498_run0 : Option (Grid 12) := box12112_28_gram498_run0Rows.map Grid.ofRows
private theorem box12112_28_gram498_run0_eq : (box12112_28_gram496_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130)) = box12112_28_gram498_run0 := by decide +kernel

private theorem box12112_28_gram498_run : box12112_28_gram496_right.bind (run row12112Orientation.signs 6 0x819484619182813261322130) = box12112_28_gram498_run0 :=
  box12112_28_gram498_run0_eq

def box12112_28_gram498 : Tree 12 := .close 6 0x819484619182813261322130
private theorem box12112_28_gram498_checked : box12112_28_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram496_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram498_run (by decide +kernel)

def box12112_28_gram496 : Tree 12 := .split 12 0xb263a285a8b5b873b563b372b832b263b372653272835382 2 3 (52494367770524) box12112_28_gram497 box12112_28_gram498
private theorem box12112_28_gram496_checked : box12112_28_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram496_run box12112_28_gram496_left_eq box12112_28_gram496_right_eq box12112_28_gram497_checked box12112_28_gram498_checked

private def box12112_28_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram495_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432b132425140314310b387549695865386b8738673b263b83240314310b38776b3b873b863b2634031b387b873b86365324381b3874285b8635382518286328132))).map Grid.toRows)
private def box12112_28_gram499_run0 : Option (Grid 12) := box12112_28_gram499_run0Rows.map Grid.ofRows
private theorem box12112_28_gram499_run0_eq : (box12112_28_gram495_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432b132425140314310b387549695865386b8738673b263b83240314310b38776b3b873b863b2634031b387b873b86365324381b3874285b8635382518286328132)) = box12112_28_gram499_run0 := by decide +kernel

private def box12112_28_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram499_run0.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432))).map Grid.toRows)
private def box12112_28_gram499_run32 : Option (Grid 12) := box12112_28_gram499_run32Rows.map Grid.ofRows
private theorem box12112_28_gram499_run32_eq : (box12112_28_gram499_run0.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432)) = box12112_28_gram499_run32 := by decide +kernel

private theorem box12112_28_gram499_run : box12112_28_gram495_right.bind (run row12112Orientation.signs 56 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432b132425140314310b387549695865386b8738673b263b83240314310b38776b3b873b863b2634031b387b873b86365324381b3874285b8635382518286328132) = box12112_28_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432b132425140314310b387549695865386b8738673b263b83240314310b38776b3b873b863b2634031b387b873b86365324381b3874285b8635382518286328132 box12112_28_gram499_run0_eq (box12112_28_gram499_run32_eq)

def box12112_28_gram499 : Tree 12 := .close 56 0x51baa1b8a8b5b1a4b873b563a152b832b432b132513242b14251431054baa2b8b3875386a8b5b563b263b8326532b432b132425140314310b387549695865386b8738673b263b83240314310b38776b3b873b863b2634031b387b873b86365324381b3874285b8635382518286328132
private theorem box12112_28_gram499_checked : box12112_28_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram499_run (by decide +kernel)

def box12112_28_gram495 : Tree 12 := .split 19 0xb873b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263 2 8 (-107688636678230) box12112_28_gram496 box12112_28_gram499
private theorem box12112_28_gram495_checked : box12112_28_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram495_run box12112_28_gram495_left_eq box12112_28_gram495_right_eq box12112_28_gram496_checked box12112_28_gram499_checked

private def box12112_28_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram494_right.bind (run row12112Orientation.signs 22 0xa8b5b873b563b2637263b37276b3b2637263b37276b3b263b372b83265325386b263b372b263b3726532b263))).map Grid.toRows)
private def box12112_28_gram500_run0 : Option (Grid 12) := box12112_28_gram500_run0Rows.map Grid.ofRows
private theorem box12112_28_gram500_run0_eq : (box12112_28_gram494_right.bind (run row12112Orientation.signs 22 0xa8b5b873b563b2637263b37276b3b2637263b37276b3b263b372b83265325386b263b372b263b3726532b263)) = box12112_28_gram500_run0 := by decide +kernel

private theorem box12112_28_gram500_run : box12112_28_gram494_right.bind (run row12112Orientation.signs 22 0xa8b5b873b563b2637263b37276b3b2637263b37276b3b263b372b83265325386b263b372b263b3726532b263) = box12112_28_gram500_run0 :=
  box12112_28_gram500_run0_eq

private def box12112_28_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram500_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram500_left : Option (Grid 12) := box12112_28_gram500_leftRows.map Grid.ofRows
private theorem box12112_28_gram500_left_eq : splitChild? row12112Orientation.signs box12112_28_gram500_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram500_left := by decide +kernel

private def box12112_28_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram500_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram500_right : Option (Grid 12) := box12112_28_gram500_rightRows.map Grid.ofRows
private theorem box12112_28_gram500_right_eq : splitChild? row12112Orientation.signs box12112_28_gram500_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram500_right := by decide +kernel

private def box12112_28_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram500_left.bind (run row12112Orientation.signs 8 0xa285b263b372a8b57283b5635382b372))).map Grid.toRows)
private def box12112_28_gram501_run0 : Option (Grid 12) := box12112_28_gram501_run0Rows.map Grid.ofRows
private theorem box12112_28_gram501_run0_eq : (box12112_28_gram500_left.bind (run row12112Orientation.signs 8 0xa285b263b372a8b57283b5635382b372)) = box12112_28_gram501_run0 := by decide +kernel

private theorem box12112_28_gram501_run : box12112_28_gram500_left.bind (run row12112Orientation.signs 8 0xa285b263b372a8b57283b5635382b372) = box12112_28_gram501_run0 :=
  box12112_28_gram501_run0_eq

private def box12112_28_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram501_run0 0 0 2 3 (52494367770524) false).map Grid.toRows)
private def box12112_28_gram501_left : Option (Grid 12) := box12112_28_gram501_leftRows.map Grid.ofRows
private theorem box12112_28_gram501_left_eq : splitChild? row12112Orientation.signs box12112_28_gram501_run0 0 0 2 3 (52494367770524) false = box12112_28_gram501_left := by decide +kernel

private def box12112_28_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram501_run0 0 0 2 3 (52494367770524) true).map Grid.toRows)
private def box12112_28_gram501_right : Option (Grid 12) := box12112_28_gram501_rightRows.map Grid.ofRows
private theorem box12112_28_gram501_right_eq : splitChild? row12112Orientation.signs box12112_28_gram501_run0 0 0 2 3 (52494367770524) true = box12112_28_gram501_right := by decide +kernel

private def box12112_28_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram501_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b2635182b372a1526532b1328132713251322130))).map Grid.toRows)
private def box12112_28_gram502_run0 : Option (Grid 12) := box12112_28_gram502_run0Rows.map Grid.ofRows
private theorem box12112_28_gram502_run0_eq : (box12112_28_gram501_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b2635182b372a1526532b1328132713251322130)) = box12112_28_gram502_run0 := by decide +kernel

private theorem box12112_28_gram502_run : box12112_28_gram501_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b2635182b372a1526532b1328132713251322130) = box12112_28_gram502_run0 :=
  box12112_28_gram502_run0_eq

def box12112_28_gram502 : Tree 12 := .close 14 0x21b7b1a57283b563b2635182b372a1526532b1328132713251322130
private theorem box12112_28_gram502_checked : box12112_28_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram502_run (by decide +kernel)

private def box12112_28_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram501_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_28_gram503_run0 : Option (Grid 12) := box12112_28_gram503_run0Rows.map Grid.ofRows
private theorem box12112_28_gram503_run0_eq : (box12112_28_gram501_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b132813251322130)) = box12112_28_gram503_run0 := by decide +kernel

private theorem box12112_28_gram503_run : box12112_28_gram501_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b563538291825182b372a1526532b132813251322130) = box12112_28_gram503_run0 :=
  box12112_28_gram503_run0_eq

def box12112_28_gram503 : Tree 12 := .close 14 0x51bab1a5a194b563538291825182b372a1526532b132813251322130
private theorem box12112_28_gram503_checked : box12112_28_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram503_run (by decide +kernel)

def box12112_28_gram501 : Tree 12 := .split 8 0xa285b263b372a8b57283b5635382b372 2 3 (52494367770524) box12112_28_gram502 box12112_28_gram503
private theorem box12112_28_gram501_checked : box12112_28_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram501_run box12112_28_gram501_left_eq box12112_28_gram501_right_eq box12112_28_gram502_checked box12112_28_gram503_checked

private def box12112_28_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram500_right.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b1a5b873b863b563a653a1526532b1325132b3875386a285b8736582b372b83286328132))).map Grid.toRows)
private def box12112_28_gram504_run0 : Option (Grid 12) := box12112_28_gram504_run0Rows.map Grid.ofRows
private theorem box12112_28_gram504_run0_eq : (box12112_28_gram500_right.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b1a5b873b863b563a653a1526532b1325132b3875386a285b8736582b372b83286328132)) = box12112_28_gram504_run0 := by decide +kernel

private theorem box12112_28_gram504_run : box12112_28_gram500_right.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b1a5b873b863b563a653a1526532b1325132b3875386a285b8736582b372b83286328132) = box12112_28_gram504_run0 :=
  box12112_28_gram504_run0_eq

def box12112_28_gram504 : Tree 12 := .close 22 0x51baa1b8a186a8b5b1a5b873b863b563a653a1526532b1325132b3875386a285b8736582b372b83286328132
private theorem box12112_28_gram504_checked : box12112_28_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram504_run (by decide +kernel)

def box12112_28_gram500 : Tree 12 := .split 22 0xa8b5b873b563b2637263b37276b3b2637263b37276b3b263b372b83265325386b263b372b263b3726532b263 2 8 (-107688636678230) box12112_28_gram501 box12112_28_gram504
private theorem box12112_28_gram500_checked : box12112_28_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram500_run box12112_28_gram500_left_eq box12112_28_gram500_right_eq box12112_28_gram501_checked box12112_28_gram504_checked

def box12112_28_gram494 : Tree 12 := .split 10 0xb376b16576837283816351628632613251322130 3 6 (-14329785043531) box12112_28_gram495 box12112_28_gram500
private theorem box12112_28_gram494_checked : box12112_28_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram492_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram494_run box12112_28_gram494_left_eq box12112_28_gram494_right_eq box12112_28_gram495_checked box12112_28_gram500_checked

def box12112_28_gram492 : Tree 12 := .split 0 0x0 2 3 (44589032599919) box12112_28_gram493 box12112_28_gram494
private theorem box12112_28_gram492_checked : box12112_28_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram492_run box12112_28_gram492_left_eq box12112_28_gram492_right_eq box12112_28_gram493_checked box12112_28_gram494_checked

private def box12112_28_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram491_right.bind (run row12112Orientation.signs 32 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063608265324031b387549695865386b873b86365324381b387b873b173b8638132213053863286b376768381635163806365826082516286326130428560828652))).map Grid.toRows)
private def box12112_28_gram505_run0 : Option (Grid 12) := box12112_28_gram505_run0Rows.map Grid.ofRows
private theorem box12112_28_gram505_run0_eq : (box12112_28_gram491_right.bind (run row12112Orientation.signs 32 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063608265324031b387549695865386b873b86365324381b387b873b173b8638132213053863286b376768381635163806365826082516286326130428560828652)) = box12112_28_gram505_run0 := by decide +kernel

private def box12112_28_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram505_run0.bind (run row12112Orientation.signs 32 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063))).map Grid.toRows)
private def box12112_28_gram505_run32 : Option (Grid 12) := box12112_28_gram505_run32Rows.map Grid.ofRows
private theorem box12112_28_gram505_run32_eq : (box12112_28_gram505_run0.bind (run row12112Orientation.signs 32 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063)) = box12112_28_gram505_run32 := by decide +kernel

private def box12112_28_gram505_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram505_run32.bind (run row12112Orientation.signs 14 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532))).map Grid.toRows)
private def box12112_28_gram505_run64 : Option (Grid 12) := box12112_28_gram505_run64Rows.map Grid.ofRows
private theorem box12112_28_gram505_run64_eq : (box12112_28_gram505_run32.bind (run row12112Orientation.signs 14 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532)) = box12112_28_gram505_run64 := by decide +kernel

private theorem box12112_28_gram505_run : box12112_28_gram491_right.bind (run row12112Orientation.signs 78 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063608265324031b387549695865386b873b86365324381b387b873b173b8638132213053863286b376768381635163806365826082516286326130428560828652) = box12112_28_gram505_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063608265324031b387549695865386b873b86365324381b387b873b173b8638132213053863286b376768381635163806365826082516286326130428560828652 box12112_28_gram505_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063 box12112_28_gram505_run32_eq (box12112_28_gram505_run64_eq))

def box12112_28_gram505 : Tree 12 := .close 78 0x54b1b581b45154ba51baa1b8a8b5b1a4b873b5636582a182b8326532b432b13281325132425121304310a2b832b8b387549695865386a8b582b3b283b873b563b263b83265325132403164804310b38753868465b873b863b2638063608265324031b387549695865386b873b86365324381b387b873b173b8638132213053863286b376768381635163806365826082516286326130428560828652
private theorem box12112_28_gram505_checked : box12112_28_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram505_run (by decide +kernel)

def box12112_28_gram491 : Tree 12 := .split 3 0x726361326032 2 8 (-96415740332584) box12112_28_gram492 box12112_28_gram505
private theorem box12112_28_gram491_checked : box12112_28_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram491_run box12112_28_gram491_left_eq box12112_28_gram491_right_eq box12112_28_gram492_checked box12112_28_gram505_checked

private def box12112_28_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram490_right.bind (run row12112Orientation.signs 5 0x72637683865265326132))).map Grid.toRows)
private def box12112_28_gram506_run0 : Option (Grid 12) := box12112_28_gram506_run0Rows.map Grid.ofRows
private theorem box12112_28_gram506_run0_eq : (box12112_28_gram490_right.bind (run row12112Orientation.signs 5 0x72637683865265326132)) = box12112_28_gram506_run0 := by decide +kernel

private theorem box12112_28_gram506_run : box12112_28_gram490_right.bind (run row12112Orientation.signs 5 0x72637683865265326132) = box12112_28_gram506_run0 :=
  box12112_28_gram506_run0_eq

private def box12112_28_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram506_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram506_left : Option (Grid 12) := box12112_28_gram506_leftRows.map Grid.ofRows
private theorem box12112_28_gram506_left_eq : splitChild? row12112Orientation.signs box12112_28_gram506_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram506_left := by decide +kernel

private def box12112_28_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram506_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram506_right : Option (Grid 12) := box12112_28_gram506_rightRows.map Grid.ofRows
private theorem box12112_28_gram506_right_eq : splitChild? row12112Orientation.signs box12112_28_gram506_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram506_right := by decide +kernel

private def box12112_28_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram506_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b3875386b8735163b372b832b387b873b863b263b372b263b372b173b263516265325386b376768372838632))).map Grid.toRows)
private def box12112_28_gram507_run0 : Option (Grid 12) := box12112_28_gram507_run0Rows.map Grid.ofRows
private theorem box12112_28_gram507_run0_eq : (box12112_28_gram506_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b3875386b8735163b372b832b387b873b863b263b372b263b372b173b263516265325386b376768372838632)) = box12112_28_gram507_run0 := by decide +kernel

private def box12112_28_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram507_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b832b387))).map Grid.toRows)
private def box12112_28_gram507_run32 : Option (Grid 12) := box12112_28_gram507_run32Rows.map Grid.ofRows
private theorem box12112_28_gram507_run32_eq : (box12112_28_gram507_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b832b387)) = box12112_28_gram507_run32 := by decide +kernel

private theorem box12112_28_gram507_run : box12112_28_gram506_left.bind (run row12112Orientation.signs 37 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b3875386b8735163b372b832b387b873b863b263b372b263b372b173b263516265325386b376768372838632) = box12112_28_gram507_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b3875386b8735163b372b832b387b873b863b263b372b263b372b173b263516265325386b376768372838632 box12112_28_gram507_run0_eq (box12112_28_gram507_run32_eq)

private def box12112_28_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram507_run32 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram507_left : Option (Grid 12) := box12112_28_gram507_leftRows.map Grid.ofRows
private theorem box12112_28_gram507_left_eq : splitChild? row12112Orientation.signs box12112_28_gram507_run32 0 0 2 3 (44589032599919) false = box12112_28_gram507_left := by decide +kernel

private def box12112_28_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram507_run32 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram507_right : Option (Grid 12) := box12112_28_gram507_rightRows.map Grid.ofRows
private theorem box12112_28_gram507_right_eq : splitChild? row12112Orientation.signs box12112_28_gram507_run32 0 0 2 3 (44589032599919) true = box12112_28_gram507_right := by decide +kernel

private def box12112_28_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram507_left.bind (run row12112Orientation.signs 30 0x51baa187a8b5a7b5b873b5637563816351636382b83275326532b132813261325132b387538676b37283b873b263826381636382b832863265322130))).map Grid.toRows)
private def box12112_28_gram508_run0 : Option (Grid 12) := box12112_28_gram508_run0Rows.map Grid.ofRows
private theorem box12112_28_gram508_run0_eq : (box12112_28_gram507_left.bind (run row12112Orientation.signs 30 0x51baa187a8b5a7b5b873b5637563816351636382b83275326532b132813261325132b387538676b37283b873b263826381636382b832863265322130)) = box12112_28_gram508_run0 := by decide +kernel

private theorem box12112_28_gram508_run : box12112_28_gram507_left.bind (run row12112Orientation.signs 30 0x51baa187a8b5a7b5b873b5637563816351636382b83275326532b132813261325132b387538676b37283b873b263826381636382b832863265322130) = box12112_28_gram508_run0 :=
  box12112_28_gram508_run0_eq

def box12112_28_gram508 : Tree 12 := .close 30 0x51baa187a8b5a7b5b873b5637563816351636382b83275326532b132813261325132b387538676b37283b873b263826381636382b832863265322130
private theorem box12112_28_gram508_checked : box12112_28_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram508_run (by decide +kernel)

private def box12112_28_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram507_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b8326532b873b263b38753867283b873b832863265322130))).map Grid.toRows)
private def box12112_28_gram509_run0 : Option (Grid 12) := box12112_28_gram509_run0Rows.map Grid.ofRows
private theorem box12112_28_gram509_run0_eq : (box12112_28_gram507_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b8326532b873b263b38753867283b873b832863265322130)) = box12112_28_gram509_run0 := by decide +kernel

private def box12112_28_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram509_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b832b387b873b263b832))).map Grid.toRows)
private def box12112_28_gram509_run32 : Option (Grid 12) := box12112_28_gram509_run32Rows.map Grid.ofRows
private theorem box12112_28_gram509_run32_eq : (box12112_28_gram509_run0.bind (run row12112Orientation.signs 8 0xb387b873b263b832b387b873b263b832)) = box12112_28_gram509_run32 := by decide +kernel

private theorem box12112_28_gram509_run : box12112_28_gram507_right.bind (run row12112Orientation.signs 40 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b8326532b873b263b38753867283b873b832863265322130) = box12112_28_gram509_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b8326532b873b263b38753867283b873b832863265322130 box12112_28_gram509_run0_eq (box12112_28_gram509_run32_eq)

private def box12112_28_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram509_run32 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram509_left : Option (Grid 12) := box12112_28_gram509_leftRows.map Grid.ofRows
private theorem box12112_28_gram509_left_eq : splitChild? row12112Orientation.signs box12112_28_gram509_run32 0 0 3 6 (9193845359897) false = box12112_28_gram509_left := by decide +kernel

private def box12112_28_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram509_run32 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram509_right : Option (Grid 12) := box12112_28_gram509_rightRows.map Grid.ofRows
private theorem box12112_28_gram509_right_eq : splitChild? row12112Orientation.signs box12112_28_gram509_run32 0 0 3 6 (9193845359897) true = box12112_28_gram509_right := by decide +kernel

private def box12112_28_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram509_left.bind (run row12112Orientation.signs 32 0xb1a5a154546151ba54969586b1a5b563b372a1526532b1325132b3875386a285a265b873b2637263b8326532b3875386a8b576b3b873b563b263b83265326132))).map Grid.toRows)
private def box12112_28_gram510_run0 : Option (Grid 12) := box12112_28_gram510_run0Rows.map Grid.ofRows
private theorem box12112_28_gram510_run0_eq : (box12112_28_gram509_left.bind (run row12112Orientation.signs 32 0xb1a5a154546151ba54969586b1a5b563b372a1526532b1325132b3875386a285a265b873b2637263b8326532b3875386a8b576b3b873b563b263b83265326132)) = box12112_28_gram510_run0 := by decide +kernel

private theorem box12112_28_gram510_run : box12112_28_gram509_left.bind (run row12112Orientation.signs 32 0xb1a5a154546151ba54969586b1a5b563b372a1526532b1325132b3875386a285a265b873b2637263b8326532b3875386a8b576b3b873b563b263b83265326132) = box12112_28_gram510_run0 :=
  box12112_28_gram510_run0_eq

def box12112_28_gram510 : Tree 12 := .close 32 0xb1a5a154546151ba54969586b1a5b563b372a1526532b1325132b3875386a285a265b873b2637263b8326532b3875386a8b576b3b873b563b263b83265326132
private theorem box12112_28_gram510_checked : box12112_28_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram510_run (by decide +kernel)

private def box12112_28_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram509_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5b563a1526532b1325132a2b85386a8b5b563b26386326532))).map Grid.toRows)
private def box12112_28_gram511_run0 : Option (Grid 12) := box12112_28_gram511_run0Rows.map Grid.ofRows
private theorem box12112_28_gram511_run0_eq : (box12112_28_gram509_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5b563a1526532b1325132a2b85386a8b5b563b26386326532)) = box12112_28_gram511_run0 := by decide +kernel

private theorem box12112_28_gram511_run : box12112_28_gram509_right.bind (run row12112Orientation.signs 15 0x51baa1b5b1a5b563a1526532b1325132a2b85386a8b5b563b26386326532) = box12112_28_gram511_run0 :=
  box12112_28_gram511_run0_eq

def box12112_28_gram511 : Tree 12 := .close 15 0x51baa1b5b1a5b563a1526532b1325132a2b85386a8b5b563b26386326532
private theorem box12112_28_gram511_checked : box12112_28_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram511_run (by decide +kernel)

def box12112_28_gram509 : Tree 12 := .split 40 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b8326532b873b263b38753867283b873b832863265322130 3 6 (9193845359897) box12112_28_gram510 box12112_28_gram511
private theorem box12112_28_gram509_checked : box12112_28_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram509_run box12112_28_gram509_left_eq box12112_28_gram509_right_eq box12112_28_gram510_checked box12112_28_gram511_checked

def box12112_28_gram507 : Tree 12 := .split 37 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b3875386b8735163b372b832b387b873b863b263b372b263b372b173b263516265325386b376768372838632 2 3 (44589032599919) box12112_28_gram508 box12112_28_gram509
private theorem box12112_28_gram507_checked : box12112_28_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram507_run box12112_28_gram507_left_eq box12112_28_gram507_right_eq box12112_28_gram508_checked box12112_28_gram509_checked

private def box12112_28_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram506_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_28_gram512_run0 : Option (Grid 12) := box12112_28_gram512_run0Rows.map Grid.ofRows
private theorem box12112_28_gram512_run0_eq : (box12112_28_gram506_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_28_gram512_run0 := by decide +kernel

private theorem box12112_28_gram512_run : box12112_28_gram506_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_28_gram512_run0 :=
  box12112_28_gram512_run0_eq

def box12112_28_gram512 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_28_gram512_checked : box12112_28_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram512_run (by decide +kernel)

def box12112_28_gram506 : Tree 12 := .split 5 0x72637683865265326132 2 8 (-96415740332584) box12112_28_gram507 box12112_28_gram512
private theorem box12112_28_gram506_checked : box12112_28_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram490_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram506_run box12112_28_gram506_left_eq box12112_28_gram506_right_eq box12112_28_gram507_checked box12112_28_gram512_checked

def box12112_28_gram490 : Tree 12 := .split 3 0x865265322130 3 6 (-2567969841817) box12112_28_gram491 box12112_28_gram506
theorem box12112_28_gram490_checked : box12112_28_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram489_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram490_run box12112_28_gram490_left_eq box12112_28_gram490_right_eq box12112_28_gram491_checked box12112_28_gram506_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

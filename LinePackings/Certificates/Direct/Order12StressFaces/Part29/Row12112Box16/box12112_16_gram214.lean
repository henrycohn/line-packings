module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram180_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_16_gram214_run0 : Option (Grid 12) := box12112_16_gram214_run0Rows.map Grid.ofRows
private theorem box12112_16_gram214_run0_eq : (box12112_16_gram180_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_16_gram214_run0 := by decide +kernel

private theorem box12112_16_gram214_run : box12112_16_gram180_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_16_gram214_run0 :=
  box12112_16_gram214_run0_eq

private def box12112_16_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram214_run0 0 0 2 8 (-137666693116436) false).map Grid.toRows)
private def box12112_16_gram214_left : Option (Grid 12) := box12112_16_gram214_leftRows.map Grid.ofRows
private theorem box12112_16_gram214_left_eq : splitChild? row12112Orientation.signs box12112_16_gram214_run0 0 0 2 8 (-137666693116436) false = box12112_16_gram214_left := by decide +kernel

private def box12112_16_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram214_run0 0 0 2 8 (-137666693116436) true).map Grid.toRows)
private def box12112_16_gram214_right : Option (Grid 12) := box12112_16_gram214_rightRows.map Grid.ofRows
private theorem box12112_16_gram214_right_eq : splitChild? row12112Orientation.signs box12112_16_gram214_run0 0 0 2 8 (-137666693116436) true = box12112_16_gram214_right := by decide +kernel

private theorem box12112_16_gram215_run : box12112_16_gram214_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram214_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram214_left

private def box12112_16_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram214_left 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram215_left : Option (Grid 12) := box12112_16_gram215_leftRows.map Grid.ofRows
private theorem box12112_16_gram215_left_eq : splitChild? row12112Orientation.signs box12112_16_gram214_left 0 0 2 3 (36109087950165) false = box12112_16_gram215_left := by decide +kernel

private def box12112_16_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram214_left 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram215_right : Option (Grid 12) := box12112_16_gram215_rightRows.map Grid.ofRows
private theorem box12112_16_gram215_right_eq : splitChild? row12112Orientation.signs box12112_16_gram214_left 0 0 2 3 (36109087950165) true = box12112_16_gram215_right := by decide +kernel

private def box12112_16_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram215_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130))).map Grid.toRows)
private def box12112_16_gram216_run0 : Option (Grid 12) := box12112_16_gram216_run0Rows.map Grid.ofRows
private theorem box12112_16_gram216_run0_eq : (box12112_16_gram215_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130)) = box12112_16_gram216_run0 := by decide +kernel

private theorem box12112_16_gram216_run : box12112_16_gram215_left.bind (run row12112Orientation.signs 6 0x421076837283865265322130) = box12112_16_gram216_run0 :=
  box12112_16_gram216_run0_eq

private def box12112_16_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram216_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram216_left : Option (Grid 12) := box12112_16_gram216_leftRows.map Grid.ofRows
private theorem box12112_16_gram216_left_eq : splitChild? row12112Orientation.signs box12112_16_gram216_run0 0 0 3 6 (3991214769448) false = box12112_16_gram216_left := by decide +kernel

private def box12112_16_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram216_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram216_right : Option (Grid 12) := box12112_16_gram216_rightRows.map Grid.ofRows
private theorem box12112_16_gram216_right_eq : splitChild? row12112Orientation.signs box12112_16_gram216_run0 0 0 3 6 (3991214769448) true = box12112_16_gram216_right := by decide +kernel

private def box12112_16_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram216_left.bind (run row12112Orientation.signs 11 0xb263b3727283728575327285b1657563b26351637632))).map Grid.toRows)
private def box12112_16_gram217_run0 : Option (Grid 12) := box12112_16_gram217_run0Rows.map Grid.ofRows
private theorem box12112_16_gram217_run0_eq : (box12112_16_gram216_left.bind (run row12112Orientation.signs 11 0xb263b3727283728575327285b1657563b26351637632)) = box12112_16_gram217_run0 := by decide +kernel

private theorem box12112_16_gram217_run : box12112_16_gram216_left.bind (run row12112Orientation.signs 11 0xb263b3727283728575327285b1657563b26351637632) = box12112_16_gram217_run0 :=
  box12112_16_gram217_run0_eq

private def box12112_16_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram217_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram217_left : Option (Grid 12) := box12112_16_gram217_leftRows.map Grid.ofRows
private theorem box12112_16_gram217_left_eq : splitChild? row12112Orientation.signs box12112_16_gram217_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram217_left := by decide +kernel

private def box12112_16_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram217_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram217_right : Option (Grid 12) := box12112_16_gram217_rightRows.map Grid.ofRows
private theorem box12112_16_gram217_right_eq : splitChild? row12112Orientation.signs box12112_16_gram217_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram217_right := by decide +kernel

private def box12112_16_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram217_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372))).map Grid.toRows)
private def box12112_16_gram218_run0 : Option (Grid 12) := box12112_16_gram218_run0Rows.map Grid.ofRows
private theorem box12112_16_gram218_run0_eq : (box12112_16_gram217_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372)) = box12112_16_gram218_run0 := by decide +kernel

private theorem box12112_16_gram218_run : box12112_16_gram217_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372) = box12112_16_gram218_run0 :=
  box12112_16_gram218_run0_eq

private def box12112_16_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram218_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram218_left : Option (Grid 12) := box12112_16_gram218_leftRows.map Grid.ofRows
private theorem box12112_16_gram218_left_eq : splitChild? row12112Orientation.signs box12112_16_gram218_run0 0 0 2 3 (29170061174128) false = box12112_16_gram218_left := by decide +kernel

private def box12112_16_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram218_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram218_right : Option (Grid 12) := box12112_16_gram218_rightRows.map Grid.ofRows
private theorem box12112_16_gram218_right_eq : splitChild? row12112Orientation.signs box12112_16_gram218_run0 0 0 2 3 (29170061174128) true = box12112_16_gram218_right := by decide +kernel

private def box12112_16_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram218_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b132813271324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b032603250322130))).map Grid.toRows)
private def box12112_16_gram219_run0 : Option (Grid 12) := box12112_16_gram219_run0Rows.map Grid.ofRows
private theorem box12112_16_gram219_run0_eq : (box12112_16_gram218_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b132813271324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b032603250322130)) = box12112_16_gram219_run0 := by decide +kernel

private def box12112_16_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram219_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432))).map Grid.toRows)
private def box12112_16_gram219_run32 : Option (Grid 12) := box12112_16_gram219_run32Rows.map Grid.ofRows
private theorem box12112_16_gram219_run32_eq : (box12112_16_gram219_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432)) = box12112_16_gram219_run32 := by decide +kernel

private theorem box12112_16_gram219_run : box12112_16_gram218_left.bind (run row12112Orientation.signs 46 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b132813271324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b032603250322130) = box12112_16_gram219_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b132813271324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b032603250322130 box12112_16_gram219_run0_eq (box12112_16_gram219_run32_eq)

def box12112_16_gram219 : Tree 12 := .close 46 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b132813271324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b032603250322130
private theorem box12112_16_gram219_checked : box12112_16_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram219_run (by decide +kernel)

private def box12112_16_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram218_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_16_gram220_run0 : Option (Grid 12) := box12112_16_gram220_run0Rows.map Grid.ofRows
private theorem box12112_16_gram220_run0_eq : (box12112_16_gram218_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_16_gram220_run0 := by decide +kernel

private theorem box12112_16_gram220_run : box12112_16_gram218_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_16_gram220_run0 :=
  box12112_16_gram220_run0_eq

def box12112_16_gram220 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_16_gram220_checked : box12112_16_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram220_run (by decide +kernel)

def box12112_16_gram218 : Tree 12 := .split 9 0xa8b5b873b563b263b372a2857283b263b372 2 3 (29170061174128) box12112_16_gram219 box12112_16_gram220
private theorem box12112_16_gram218_checked : box12112_16_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram218_run box12112_16_gram218_left_eq box12112_16_gram218_right_eq box12112_16_gram219_checked box12112_16_gram220_checked

private def box12112_16_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram217_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b5b873b563b263b372b832653281327283b26381635382b3728632))).map Grid.toRows)
private def box12112_16_gram221_run0 : Option (Grid 12) := box12112_16_gram221_run0Rows.map Grid.ofRows
private theorem box12112_16_gram221_run0_eq : (box12112_16_gram217_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b5b873b563b263b372b832653281327283b26381635382b3728632)) = box12112_16_gram221_run0 := by decide +kernel

private theorem box12112_16_gram221_run : box12112_16_gram217_right.bind (run row12112Orientation.signs 25 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b5b873b563b263b372b832653281327283b26381635382b3728632) = box12112_16_gram221_run0 :=
  box12112_16_gram221_run0_eq

def box12112_16_gram221 : Tree 12 := .close 25 0x51baa1b8b1a5b873b563b372a152b1325132a2b85386a8b5b873b563b263b372b832653281327283b26381635382b3728632
private theorem box12112_16_gram221_checked : box12112_16_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram221_run (by decide +kernel)

def box12112_16_gram217 : Tree 12 := .split 11 0xb263b3727283728575327285b1657563b26351637632 2 8 (-149210258988271) box12112_16_gram218 box12112_16_gram221
private theorem box12112_16_gram217_checked : box12112_16_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram217_run box12112_16_gram217_left_eq box12112_16_gram217_right_eq box12112_16_gram218_checked box12112_16_gram221_checked

private def box12112_16_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram216_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b1657283b263b3727285753272857563b263516365326132))).map Grid.toRows)
private def box12112_16_gram222_run0 : Option (Grid 12) := box12112_16_gram222_run0Rows.map Grid.ofRows
private theorem box12112_16_gram222_run0_eq : (box12112_16_gram216_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b1657283b263b3727285753272857563b263516365326132)) = box12112_16_gram222_run0 := by decide +kernel

private theorem box12112_16_gram222_run : box12112_16_gram216_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b1657283b263b3727285753272857563b263516365326132) = box12112_16_gram222_run0 :=
  box12112_16_gram222_run0_eq

private def box12112_16_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram222_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram222_left : Option (Grid 12) := box12112_16_gram222_leftRows.map Grid.ofRows
private theorem box12112_16_gram222_left_eq : splitChild? row12112Orientation.signs box12112_16_gram222_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram222_left := by decide +kernel

private def box12112_16_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram222_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram222_right : Option (Grid 12) := box12112_16_gram222_rightRows.map Grid.ofRows
private theorem box12112_16_gram222_right_eq : splitChild? row12112Orientation.signs box12112_16_gram222_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram222_right := by decide +kernel

private def box12112_16_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram222_left.bind (run row12112Orientation.signs 5 0xb263b37254ba7283b563))).map Grid.toRows)
private def box12112_16_gram223_run0 : Option (Grid 12) := box12112_16_gram223_run0Rows.map Grid.ofRows
private theorem box12112_16_gram223_run0_eq : (box12112_16_gram222_left.bind (run row12112Orientation.signs 5 0xb263b37254ba7283b563)) = box12112_16_gram223_run0 := by decide +kernel

private theorem box12112_16_gram223_run : box12112_16_gram222_left.bind (run row12112Orientation.signs 5 0xb263b37254ba7283b563) = box12112_16_gram223_run0 :=
  box12112_16_gram223_run0_eq

private def box12112_16_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram223_run0 0 0 2 3 (29170061174128) false).map Grid.toRows)
private def box12112_16_gram223_left : Option (Grid 12) := box12112_16_gram223_leftRows.map Grid.ofRows
private theorem box12112_16_gram223_left_eq : splitChild? row12112Orientation.signs box12112_16_gram223_run0 0 0 2 3 (29170061174128) false = box12112_16_gram223_left := by decide +kernel

private def box12112_16_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram223_run0 0 0 2 3 (29170061174128) true).map Grid.toRows)
private def box12112_16_gram223_right : Option (Grid 12) := box12112_16_gram223_rightRows.map Grid.ofRows
private theorem box12112_16_gram223_right_eq : splitChild? row12112Orientation.signs box12112_16_gram223_run0 0 0 2 3 (29170061174128) true = box12112_16_gram223_right := by decide +kernel

private def box12112_16_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram223_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a152b432513242b14251421054baa2b8a8b57283b873b563b2635382b372b8326532b432b1326132513242512130))).map Grid.toRows)
private def box12112_16_gram224_run0 : Option (Grid 12) := box12112_16_gram224_run0Rows.map Grid.ofRows
private theorem box12112_16_gram224_run0_eq : (box12112_16_gram223_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a152b432513242b14251421054baa2b8a8b57283b873b563b2635382b372b8326532b432b1326132513242512130)) = box12112_16_gram224_run0 := by decide +kernel

private theorem box12112_16_gram224_run : box12112_16_gram223_left.bind (run row12112Orientation.signs 26 0x31b6b1a4b372a152b432513242b14251421054baa2b8a8b57283b873b563b2635382b372b8326532b432b1326132513242512130) = box12112_16_gram224_run0 :=
  box12112_16_gram224_run0_eq

def box12112_16_gram224 : Tree 12 := .close 26 0x31b6b1a4b372a152b432513242b14251421054baa2b8a8b57283b873b563b2635382b372b8326532b432b1326132513242512130
private theorem box12112_16_gram224_checked : box12112_16_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram224_run (by decide +kernel)

private def box12112_16_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram223_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183816393628632b1326132513292712130))).map Grid.toRows)
private def box12112_16_gram225_run0 : Option (Grid 12) := box12112_16_gram225_run0Rows.map Grid.ofRows
private theorem box12112_16_gram225_run0_eq : (box12112_16_gram223_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183816393628632b1326132513292712130)) = box12112_16_gram225_run0 := by decide +kernel

private theorem box12112_16_gram225_run : box12112_16_gram223_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183816393628632b1326132513292712130) = box12112_16_gram225_run0 :=
  box12112_16_gram225_run0_eq

def box12112_16_gram225 : Tree 12 := .close 11 0xb1a5a1949183816393628632b1326132513292712130
private theorem box12112_16_gram225_checked : box12112_16_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram225_run (by decide +kernel)

def box12112_16_gram223 : Tree 12 := .split 5 0xb263b37254ba7283b563 2 3 (29170061174128) box12112_16_gram224 box12112_16_gram225
private theorem box12112_16_gram223_checked : box12112_16_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram223_run box12112_16_gram223_left_eq box12112_16_gram223_right_eq box12112_16_gram224_checked box12112_16_gram225_checked

private def box12112_16_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram222_right.bind (run row12112Orientation.signs 25 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632))).map Grid.toRows)
private def box12112_16_gram226_run0 : Option (Grid 12) := box12112_16_gram226_run0Rows.map Grid.ofRows
private theorem box12112_16_gram226_run0_eq : (box12112_16_gram222_right.bind (run row12112Orientation.signs 25 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632)) = box12112_16_gram226_run0 := by decide +kernel

private theorem box12112_16_gram226_run : box12112_16_gram222_right.bind (run row12112Orientation.signs 25 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632) = box12112_16_gram226_run0 :=
  box12112_16_gram226_run0_eq

def box12112_16_gram226 : Tree 12 := .close 25 0x51baa1b8a186a8b5b1a5b873b563a6b2b372a1526532b13281325132a2b85386a8b57283b873b563b2638163b372b8328632
private theorem box12112_16_gram226_checked : box12112_16_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram222_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram226_run (by decide +kernel)

def box12112_16_gram222 : Tree 12 := .split 16 0xb263b372b263b372b1657283b263b3727285753272857563b263516365326132 2 8 (-149210258988271) box12112_16_gram223 box12112_16_gram226
private theorem box12112_16_gram222_checked : box12112_16_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram222_run box12112_16_gram222_left_eq box12112_16_gram222_right_eq box12112_16_gram223_checked box12112_16_gram226_checked

def box12112_16_gram216 : Tree 12 := .split 6 0x421076837283865265322130 3 6 (3991214769448) box12112_16_gram217 box12112_16_gram222
private theorem box12112_16_gram216_checked : box12112_16_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram216_run box12112_16_gram216_left_eq box12112_16_gram216_right_eq box12112_16_gram217_checked box12112_16_gram222_checked

private def box12112_16_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram215_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752172837263506386526532513260322130))).map Grid.toRows)
private def box12112_16_gram227_run0 : Option (Grid 12) := box12112_16_gram227_run0Rows.map Grid.ofRows
private theorem box12112_16_gram227_run0_eq : (box12112_16_gram215_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752172837263506386526532513260322130)) = box12112_16_gram227_run0 := by decide +kernel

private theorem box12112_16_gram227_run : box12112_16_gram215_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752172837263506386526532513260322130) = box12112_16_gram227_run0 :=
  box12112_16_gram227_run0_eq

private def box12112_16_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram227_run0 0 0 3 6 (3991214769448) false).map Grid.toRows)
private def box12112_16_gram227_left : Option (Grid 12) := box12112_16_gram227_leftRows.map Grid.ofRows
private theorem box12112_16_gram227_left_eq : splitChild? row12112Orientation.signs box12112_16_gram227_run0 0 0 3 6 (3991214769448) false = box12112_16_gram227_left := by decide +kernel

private def box12112_16_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram227_run0 0 0 3 6 (3991214769448) true).map Grid.toRows)
private def box12112_16_gram227_right : Option (Grid 12) := box12112_16_gram227_rightRows.map Grid.ofRows
private theorem box12112_16_gram227_right_eq : splitChild? row12112Orientation.signs box12112_16_gram227_run0 0 0 3 6 (3991214769448) true = box12112_16_gram227_right := by decide +kernel

private def box12112_16_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram227_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271))).map Grid.toRows)
private def box12112_16_gram228_run0 : Option (Grid 12) := box12112_16_gram228_run0Rows.map Grid.ofRows
private theorem box12112_16_gram228_run0_eq : (box12112_16_gram227_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271)) = box12112_16_gram228_run0 := by decide +kernel

private theorem box12112_16_gram228_run : box12112_16_gram227_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271) = box12112_16_gram228_run0 :=
  box12112_16_gram228_run0_eq

private def box12112_16_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram228_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram228_left : Option (Grid 12) := box12112_16_gram228_leftRows.map Grid.ofRows
private theorem box12112_16_gram228_left_eq : splitChild? row12112Orientation.signs box12112_16_gram228_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram228_left := by decide +kernel

private def box12112_16_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram228_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram228_right : Option (Grid 12) := box12112_16_gram228_rightRows.map Grid.ofRows
private theorem box12112_16_gram228_right_eq : splitChild? row12112Orientation.signs box12112_16_gram228_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram228_right := by decide +kernel

private def box12112_16_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram228_left.bind (run row12112Orientation.signs 32 0x54bab5635463b372b4324321429742969286b263b3727431869064809086b263b3729271907140318690b263b372713284914391907172859183b26393629062753271327032b38792867283b8638152805286328132))).map Grid.toRows)
private def box12112_16_gram229_run0 : Option (Grid 12) := box12112_16_gram229_run0Rows.map Grid.ofRows
private theorem box12112_16_gram229_run0_eq : (box12112_16_gram228_left.bind (run row12112Orientation.signs 32 0x54bab5635463b372b4324321429742969286b263b3727431869064809086b263b3729271907140318690b263b372713284914391907172859183b26393629062753271327032b38792867283b8638152805286328132)) = box12112_16_gram229_run0 := by decide +kernel

private def box12112_16_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram229_run0.bind (run row12112Orientation.signs 11 0x54bab5635463b372b4324321429742969286b263b372))).map Grid.toRows)
private def box12112_16_gram229_run32 : Option (Grid 12) := box12112_16_gram229_run32Rows.map Grid.ofRows
private theorem box12112_16_gram229_run32_eq : (box12112_16_gram229_run0.bind (run row12112Orientation.signs 11 0x54bab5635463b372b4324321429742969286b263b372)) = box12112_16_gram229_run32 := by decide +kernel

private theorem box12112_16_gram229_run : box12112_16_gram228_left.bind (run row12112Orientation.signs 43 0x54bab5635463b372b4324321429742969286b263b3727431869064809086b263b3729271907140318690b263b372713284914391907172859183b26393629062753271327032b38792867283b8638152805286328132) = box12112_16_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x54bab5635463b372b4324321429742969286b263b3727431869064809086b263b3729271907140318690b263b372713284914391907172859183b26393629062753271327032b38792867283b8638152805286328132 box12112_16_gram229_run0_eq (box12112_16_gram229_run32_eq)

def box12112_16_gram229 : Tree 12 := .close 43 0x54bab5635463b372b4324321429742969286b263b3727431869064809086b263b3729271907140318690b263b372713284914391907172859183b26393629062753271327032b38792867283b8638152805286328132
private theorem box12112_16_gram229_checked : box12112_16_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram229_run (by decide +kernel)

private def box12112_16_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram228_right.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372a194728391838132))).map Grid.toRows)
private def box12112_16_gram230_run0 : Option (Grid 12) := box12112_16_gram230_run0Rows.map Grid.ofRows
private theorem box12112_16_gram230_run0_eq : (box12112_16_gram228_right.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372a194728391838132)) = box12112_16_gram230_run0 := by decide +kernel

private theorem box12112_16_gram230_run : box12112_16_gram228_right.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372a194728391838132) = box12112_16_gram230_run0 :=
  box12112_16_gram230_run0_eq

def box12112_16_gram230 : Tree 12 := .close 22 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372a194728391838132
private theorem box12112_16_gram230_checked : box12112_16_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram230_run (by decide +kernel)

def box12112_16_gram228 : Tree 12 := .split 7 0xb2639362b1626532613260329271 2 8 (-149210258988271) box12112_16_gram229 box12112_16_gram230
private theorem box12112_16_gram228_checked : box12112_16_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram228_run box12112_16_gram228_left_eq box12112_16_gram228_right_eq box12112_16_gram229_checked box12112_16_gram230_checked

private def box12112_16_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram227_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b37293629271b165b2636532))).map Grid.toRows)
private def box12112_16_gram231_run0 : Option (Grid 12) := box12112_16_gram231_run0Rows.map Grid.ofRows
private theorem box12112_16_gram231_run0_eq : (box12112_16_gram227_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b37293629271b165b2636532)) = box12112_16_gram231_run0 := by decide +kernel

private theorem box12112_16_gram231_run : box12112_16_gram227_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b372b263b37293629271b165b2636532) = box12112_16_gram231_run0 :=
  box12112_16_gram231_run0_eq

private def box12112_16_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram231_run0 0 0 2 8 (-149210258988271) false).map Grid.toRows)
private def box12112_16_gram231_left : Option (Grid 12) := box12112_16_gram231_leftRows.map Grid.ofRows
private theorem box12112_16_gram231_left_eq : splitChild? row12112Orientation.signs box12112_16_gram231_run0 0 0 2 8 (-149210258988271) false = box12112_16_gram231_left := by decide +kernel

private def box12112_16_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram231_run0 0 0 2 8 (-149210258988271) true).map Grid.toRows)
private def box12112_16_gram231_right : Option (Grid 12) := box12112_16_gram231_rightRows.map Grid.ofRows
private theorem box12112_16_gram231_right_eq : splitChild? row12112Orientation.signs box12112_16_gram231_run0 0 0 2 8 (-149210258988271) true = box12112_16_gram231_right := by decide +kernel

private def box12112_16_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram231_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b563b2635082b1328132))).map Grid.toRows)
private def box12112_16_gram232_run0 : Option (Grid 12) := box12112_16_gram232_run0Rows.map Grid.ofRows
private theorem box12112_16_gram232_run0_eq : (box12112_16_gram231_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b563b2635082b1328132)) = box12112_16_gram232_run0 := by decide +kernel

private theorem box12112_16_gram232_run : box12112_16_gram231_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b563b2635082b1328132) = box12112_16_gram232_run0 :=
  box12112_16_gram232_run0_eq

def box12112_16_gram232 : Tree 12 := .close 14 0xa0525032a2b1a051532151bab1a5a1949183b563b2635082b1328132
private theorem box12112_16_gram232_checked : box12112_16_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram232_run (by decide +kernel)

private def box12112_16_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram231_right.bind (run row12112Orientation.signs 14 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3727283b1328132))).map Grid.toRows)
private def box12112_16_gram233_run0 : Option (Grid 12) := box12112_16_gram233_run0Rows.map Grid.ofRows
private theorem box12112_16_gram233_run0_eq : (box12112_16_gram231_right.bind (run row12112Orientation.signs 14 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3727283b1328132)) = box12112_16_gram233_run0 := by decide +kernel

private theorem box12112_16_gram233_run : box12112_16_gram231_right.bind (run row12112Orientation.signs 14 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3727283b1328132) = box12112_16_gram233_run0 :=
  box12112_16_gram233_run0_eq

def box12112_16_gram233 : Tree 12 := .close 14 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3727283b1328132
private theorem box12112_16_gram233_checked : box12112_16_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram233_run (by decide +kernel)

def box12112_16_gram231 : Tree 12 := .split 14 0xb372b263b372b263b372b263b372b263b37293629271b165b2636532 2 8 (-149210258988271) box12112_16_gram232 box12112_16_gram233
private theorem box12112_16_gram231_checked : box12112_16_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram231_run box12112_16_gram231_left_eq box12112_16_gram231_right_eq box12112_16_gram232_checked box12112_16_gram233_checked

def box12112_16_gram227 : Tree 12 := .split 15 0x728575327285753272855032752172837263506386526532513260322130 3 6 (3991214769448) box12112_16_gram228 box12112_16_gram231
private theorem box12112_16_gram227_checked : box12112_16_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram227_run box12112_16_gram227_left_eq box12112_16_gram227_right_eq box12112_16_gram228_checked box12112_16_gram231_checked

def box12112_16_gram215 : Tree 12 := .split 0 0x0 2 3 (36109087950165) box12112_16_gram216 box12112_16_gram227
private theorem box12112_16_gram215_checked : box12112_16_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram214_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram215_run box12112_16_gram215_left_eq box12112_16_gram215_right_eq box12112_16_gram216_checked box12112_16_gram227_checked

private def box12112_16_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram214_right.bind (run row12112Orientation.signs 2 0x76838652))).map Grid.toRows)
private def box12112_16_gram234_run0 : Option (Grid 12) := box12112_16_gram234_run0Rows.map Grid.ofRows
private theorem box12112_16_gram234_run0_eq : (box12112_16_gram214_right.bind (run row12112Orientation.signs 2 0x76838652)) = box12112_16_gram234_run0 := by decide +kernel

private theorem box12112_16_gram234_run : box12112_16_gram214_right.bind (run row12112Orientation.signs 2 0x76838652) = box12112_16_gram234_run0 :=
  box12112_16_gram234_run0_eq

private def box12112_16_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram234_run0 0 0 2 3 (36109087950165) false).map Grid.toRows)
private def box12112_16_gram234_left : Option (Grid 12) := box12112_16_gram234_leftRows.map Grid.ofRows
private theorem box12112_16_gram234_left_eq : splitChild? row12112Orientation.signs box12112_16_gram234_run0 0 0 2 3 (36109087950165) false = box12112_16_gram234_left := by decide +kernel

private def box12112_16_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram234_run0 0 0 2 3 (36109087950165) true).map Grid.toRows)
private def box12112_16_gram234_right : Option (Grid 12) := box12112_16_gram234_rightRows.map Grid.ofRows
private theorem box12112_16_gram234_right_eq : splitChild? row12112Orientation.signs box12112_16_gram234_run0 0 0 2 3 (36109087950165) true = box12112_16_gram234_right := by decide +kernel

private def box12112_16_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram234_left.bind (run row12112Orientation.signs 32 0x325151baa187a8b5a7b5b1a5b873b5637563b372b83275326532b1325132b387538676b3b873b173b863b2635163b372653281325386b27676837283726381638632653261322130))).map Grid.toRows)
private def box12112_16_gram235_run0 : Option (Grid 12) := box12112_16_gram235_run0Rows.map Grid.ofRows
private theorem box12112_16_gram235_run0_eq : (box12112_16_gram234_left.bind (run row12112Orientation.signs 32 0x325151baa187a8b5a7b5b1a5b873b5637563b372b83275326532b1325132b387538676b3b873b173b863b2635163b372653281325386b27676837283726381638632653261322130)) = box12112_16_gram235_run0 := by decide +kernel

private def box12112_16_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram235_run0.bind (run row12112Orientation.signs 4 0x325151baa187a8b5))).map Grid.toRows)
private def box12112_16_gram235_run32 : Option (Grid 12) := box12112_16_gram235_run32Rows.map Grid.ofRows
private theorem box12112_16_gram235_run32_eq : (box12112_16_gram235_run0.bind (run row12112Orientation.signs 4 0x325151baa187a8b5)) = box12112_16_gram235_run32 := by decide +kernel

private theorem box12112_16_gram235_run : box12112_16_gram234_left.bind (run row12112Orientation.signs 36 0x325151baa187a8b5a7b5b1a5b873b5637563b372b83275326532b1325132b387538676b3b873b173b863b2635163b372653281325386b27676837283726381638632653261322130) = box12112_16_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x325151baa187a8b5a7b5b1a5b873b5637563b372b83275326532b1325132b387538676b3b873b173b863b2635163b372653281325386b27676837283726381638632653261322130 box12112_16_gram235_run0_eq (box12112_16_gram235_run32_eq)

def box12112_16_gram235 : Tree 12 := .close 36 0x325151baa187a8b5a7b5b1a5b873b5637563b372b83275326532b1325132b387538676b3b873b173b863b2635163b372653281325386b27676837283726381638632653261322130
private theorem box12112_16_gram235_checked : box12112_16_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram235_run (by decide +kernel)

private def box12112_16_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram234_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a152b1325132a2b8a8b5a285b873b563b263b372b83265325386b263b372b263b3728132b2767683728372638163b1628632653261322130))).map Grid.toRows)
private def box12112_16_gram236_run0 : Option (Grid 12) := box12112_16_gram236_run0Rows.map Grid.ofRows
private theorem box12112_16_gram236_run0_eq : (box12112_16_gram234_right.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a152b1325132a2b8a8b5a285b873b563b263b372b83265325386b263b372b263b3728132b2767683728372638163b1628632653261322130)) = box12112_16_gram236_run0 := by decide +kernel

private def box12112_16_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram236_run0.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_16_gram236_run32 : Option (Grid 12) := box12112_16_gram236_run32Rows.map Grid.ofRows
private theorem box12112_16_gram236_run32_eq : (box12112_16_gram236_run0.bind (run row12112Orientation.signs 1 0x8152)) = box12112_16_gram236_run32 := by decide +kernel

private theorem box12112_16_gram236_run : box12112_16_gram234_right.bind (run row12112Orientation.signs 33 0x81528132825151bab1a5a152b1325132a2b8a8b5a285b873b563b263b372b83265325386b263b372b263b3728132b2767683728372638163b1628632653261322130) = box12112_16_gram236_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x81528132825151bab1a5a152b1325132a2b8a8b5a285b873b563b263b372b83265325386b263b372b263b3728132b2767683728372638163b1628632653261322130 box12112_16_gram236_run0_eq (box12112_16_gram236_run32_eq)

def box12112_16_gram236 : Tree 12 := .close 33 0x81528132825151bab1a5a152b1325132a2b8a8b5a285b873b563b263b372b83265325386b263b372b263b3728132b2767683728372638163b1628632653261322130
private theorem box12112_16_gram236_checked : box12112_16_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram236_run (by decide +kernel)

def box12112_16_gram234 : Tree 12 := .split 2 0x76838652 2 3 (36109087950165) box12112_16_gram235 box12112_16_gram236
private theorem box12112_16_gram234_checked : box12112_16_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram214_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram234_run box12112_16_gram234_left_eq box12112_16_gram234_right_eq box12112_16_gram235_checked box12112_16_gram236_checked

def box12112_16_gram214 : Tree 12 := .split 3 0x516265326132 2 8 (-137666693116436) box12112_16_gram215 box12112_16_gram234
theorem box12112_16_gram214_checked : box12112_16_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram214_run box12112_16_gram214_left_eq box12112_16_gram214_right_eq box12112_16_gram215_checked box12112_16_gram234_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

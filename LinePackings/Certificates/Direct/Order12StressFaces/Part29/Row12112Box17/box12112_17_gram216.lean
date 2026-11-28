module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram182_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_17_gram216_run0 : Option (Grid 12) := box12112_17_gram216_run0Rows.map Grid.ofRows
private theorem box12112_17_gram216_run0_eq : (box12112_17_gram182_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_17_gram216_run0 := by decide +kernel

private theorem box12112_17_gram216_run : box12112_17_gram182_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_17_gram216_run0 :=
  box12112_17_gram216_run0_eq

private def box12112_17_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram216_run0 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram216_left : Option (Grid 12) := box12112_17_gram216_leftRows.map Grid.ofRows
private theorem box12112_17_gram216_left_eq : splitChild? row12112Orientation.signs box12112_17_gram216_run0 0 0 2 8 (-137985745758452) false = box12112_17_gram216_left := by decide +kernel

private def box12112_17_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram216_run0 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram216_right : Option (Grid 12) := box12112_17_gram216_rightRows.map Grid.ofRows
private theorem box12112_17_gram216_right_eq : splitChild? row12112Orientation.signs box12112_17_gram216_run0 0 0 2 8 (-137985745758452) true = box12112_17_gram216_right := by decide +kernel

private def box12112_17_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram216_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_17_gram217_run0 : Option (Grid 12) := box12112_17_gram217_run0Rows.map Grid.ofRows
private theorem box12112_17_gram217_run0_eq : (box12112_17_gram216_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_17_gram217_run0 := by decide +kernel

private theorem box12112_17_gram217_run : box12112_17_gram216_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_17_gram217_run0 :=
  box12112_17_gram217_run0_eq

private def box12112_17_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram217_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram217_left : Option (Grid 12) := box12112_17_gram217_leftRows.map Grid.ofRows
private theorem box12112_17_gram217_left_eq : splitChild? row12112Orientation.signs box12112_17_gram217_run0 0 0 2 3 (36519799600684) false = box12112_17_gram217_left := by decide +kernel

private def box12112_17_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram217_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram217_right : Option (Grid 12) := box12112_17_gram217_rightRows.map Grid.ofRows
private theorem box12112_17_gram217_right_eq : splitChild? row12112Orientation.signs box12112_17_gram217_run0 0 0 2 3 (36519799600684) true = box12112_17_gram217_right := by decide +kernel

private def box12112_17_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram217_left.bind (run row12112Orientation.signs 5 0x76837283865265322130))).map Grid.toRows)
private def box12112_17_gram218_run0 : Option (Grid 12) := box12112_17_gram218_run0Rows.map Grid.ofRows
private theorem box12112_17_gram218_run0_eq : (box12112_17_gram217_left.bind (run row12112Orientation.signs 5 0x76837283865265322130)) = box12112_17_gram218_run0 := by decide +kernel

private theorem box12112_17_gram218_run : box12112_17_gram217_left.bind (run row12112Orientation.signs 5 0x76837283865265322130) = box12112_17_gram218_run0 :=
  box12112_17_gram218_run0_eq

private def box12112_17_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram218_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram218_left : Option (Grid 12) := box12112_17_gram218_leftRows.map Grid.ofRows
private theorem box12112_17_gram218_left_eq : splitChild? row12112Orientation.signs box12112_17_gram218_run0 0 0 3 6 (4418503317507) false = box12112_17_gram218_left := by decide +kernel

private def box12112_17_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram218_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram218_right : Option (Grid 12) := box12112_17_gram218_rightRows.map Grid.ofRows
private theorem box12112_17_gram218_right_eq : splitChild? row12112Orientation.signs box12112_17_gram218_run0 0 0 3 6 (4418503317507) true = box12112_17_gram218_right := by decide +kernel

private def box12112_17_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram218_left.bind (run row12112Orientation.signs 17 0xb263b372b165b263b372728372857532728575327285753272857563b26351637632))).map Grid.toRows)
private def box12112_17_gram219_run0 : Option (Grid 12) := box12112_17_gram219_run0Rows.map Grid.ofRows
private theorem box12112_17_gram219_run0_eq : (box12112_17_gram218_left.bind (run row12112Orientation.signs 17 0xb263b372b165b263b372728372857532728575327285753272857563b26351637632)) = box12112_17_gram219_run0 := by decide +kernel

private theorem box12112_17_gram219_run : box12112_17_gram218_left.bind (run row12112Orientation.signs 17 0xb263b372b165b263b372728372857532728575327285753272857563b26351637632) = box12112_17_gram219_run0 :=
  box12112_17_gram219_run0_eq

private def box12112_17_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram219_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram219_left : Option (Grid 12) := box12112_17_gram219_leftRows.map Grid.ofRows
private theorem box12112_17_gram219_left_eq : splitChild? row12112Orientation.signs box12112_17_gram219_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram219_left := by decide +kernel

private def box12112_17_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram219_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram219_right : Option (Grid 12) := box12112_17_gram219_rightRows.map Grid.ofRows
private theorem box12112_17_gram219_right_eq : splitChild? row12112Orientation.signs box12112_17_gram219_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram219_right := by decide +kernel

private def box12112_17_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram219_left.bind (run row12112Orientation.signs 7 0xa8b5b873b563b263b372b263b372))).map Grid.toRows)
private def box12112_17_gram220_run0 : Option (Grid 12) := box12112_17_gram220_run0Rows.map Grid.ofRows
private theorem box12112_17_gram220_run0_eq : (box12112_17_gram219_left.bind (run row12112Orientation.signs 7 0xa8b5b873b563b263b372b263b372)) = box12112_17_gram220_run0 := by decide +kernel

private theorem box12112_17_gram220_run : box12112_17_gram219_left.bind (run row12112Orientation.signs 7 0xa8b5b873b563b263b372b263b372) = box12112_17_gram220_run0 :=
  box12112_17_gram220_run0_eq

private def box12112_17_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram220_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram220_left : Option (Grid 12) := box12112_17_gram220_leftRows.map Grid.ofRows
private theorem box12112_17_gram220_left_eq : splitChild? row12112Orientation.signs box12112_17_gram220_run0 0 0 2 3 (29646888894187) false = box12112_17_gram220_left := by decide +kernel

private def box12112_17_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram220_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram220_right : Option (Grid 12) := box12112_17_gram220_rightRows.map Grid.ofRows
private theorem box12112_17_gram220_right_eq : splitChild? row12112Orientation.signs box12112_17_gram220_run0 0 0 2 3 (29646888894187) true = box12112_17_gram220_right := by decide +kernel

private def box12112_17_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram220_left.bind (run row12112Orientation.signs 32 0xb1a4b432b1324231a1504310a0b8a8b5b873b863b563b263b06343b2b37242514051421054baa0857283b563b26351635382b37280625062863265326132603250322130))).map Grid.toRows)
private def box12112_17_gram221_run0 : Option (Grid 12) := box12112_17_gram221_run0Rows.map Grid.ofRows
private theorem box12112_17_gram221_run0_eq : (box12112_17_gram220_left.bind (run row12112Orientation.signs 32 0xb1a4b432b1324231a1504310a0b8a8b5b873b863b563b263b06343b2b37242514051421054baa0857283b563b26351635382b37280625062863265326132603250322130)) = box12112_17_gram221_run0 := by decide +kernel

private def box12112_17_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram221_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_17_gram221_run32 : Option (Grid 12) := box12112_17_gram221_run32Rows.map Grid.ofRows
private theorem box12112_17_gram221_run32_eq : (box12112_17_gram221_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_17_gram221_run32 := by decide +kernel

private theorem box12112_17_gram221_run : box12112_17_gram220_left.bind (run row12112Orientation.signs 34 0xb1a4b432b1324231a1504310a0b8a8b5b873b863b563b263b06343b2b37242514051421054baa0857283b563b26351635382b37280625062863265326132603250322130) = box12112_17_gram221_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b1324231a1504310a0b8a8b5b873b863b563b263b06343b2b37242514051421054baa0857283b563b26351635382b37280625062863265326132603250322130 box12112_17_gram221_run0_eq (box12112_17_gram221_run32_eq)

def box12112_17_gram221 : Tree 12 := .close 34 0xb1a4b432b1324231a1504310a0b8a8b5b873b863b563b263b06343b2b37242514051421054baa0857283b563b26351635382b37280625062863265326132603250322130
private theorem box12112_17_gram221_checked : box12112_17_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram220_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram221_run (by decide +kernel)

private def box12112_17_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram220_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_17_gram222_run0 : Option (Grid 12) := box12112_17_gram222_run0Rows.map Grid.ofRows
private theorem box12112_17_gram222_run0_eq : (box12112_17_gram220_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_17_gram222_run0 := by decide +kernel

private theorem box12112_17_gram222_run : box12112_17_gram220_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_17_gram222_run0 :=
  box12112_17_gram222_run0_eq

def box12112_17_gram222 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_17_gram222_checked : box12112_17_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram220_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram222_run (by decide +kernel)

def box12112_17_gram220 : Tree 12 := .split 7 0xa8b5b873b563b263b372b263b372 2 3 (29646888894187) box12112_17_gram221 box12112_17_gram222
private theorem box12112_17_gram220_checked : box12112_17_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram220_run box12112_17_gram220_left_eq box12112_17_gram220_right_eq box12112_17_gram221_checked box12112_17_gram222_checked

private def box12112_17_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram219_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b37281327283b2638163b3728632))).map Grid.toRows)
private def box12112_17_gram223_run0 : Option (Grid 12) := box12112_17_gram223_run0Rows.map Grid.ofRows
private theorem box12112_17_gram223_run0_eq : (box12112_17_gram219_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b37281327283b2638163b3728632)) = box12112_17_gram223_run0 := by decide +kernel

private theorem box12112_17_gram223_run : box12112_17_gram219_right.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b873b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b37281327283b2638163b3728632) = box12112_17_gram223_run0 :=
  box12112_17_gram223_run0_eq

def box12112_17_gram223 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5b873b563b372a1526532b1325132a2b85386a8b5b873b863b563b263b37281327283b2638163b3728632
private theorem box12112_17_gram223_checked : box12112_17_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram223_run (by decide +kernel)

def box12112_17_gram219 : Tree 12 := .split 17 0xb263b372b165b263b372728372857532728575327285753272857563b26351637632 2 8 (-149506922515528) box12112_17_gram220 box12112_17_gram223
private theorem box12112_17_gram219_checked : box12112_17_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram219_run box12112_17_gram219_left_eq box12112_17_gram219_right_eq box12112_17_gram220_checked box12112_17_gram223_checked

private def box12112_17_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram218_right.bind (run row12112Orientation.signs 15 0xb263b3727285b165b263b37275327285753272857563b263516365326132))).map Grid.toRows)
private def box12112_17_gram224_run0 : Option (Grid 12) := box12112_17_gram224_run0Rows.map Grid.ofRows
private theorem box12112_17_gram224_run0_eq : (box12112_17_gram218_right.bind (run row12112Orientation.signs 15 0xb263b3727285b165b263b37275327285753272857563b263516365326132)) = box12112_17_gram224_run0 := by decide +kernel

private theorem box12112_17_gram224_run : box12112_17_gram218_right.bind (run row12112Orientation.signs 15 0xb263b3727285b165b263b37275327285753272857563b263516365326132) = box12112_17_gram224_run0 :=
  box12112_17_gram224_run0_eq

private def box12112_17_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram224_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram224_left : Option (Grid 12) := box12112_17_gram224_leftRows.map Grid.ofRows
private theorem box12112_17_gram224_left_eq : splitChild? row12112Orientation.signs box12112_17_gram224_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram224_left := by decide +kernel

private def box12112_17_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram224_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram224_right : Option (Grid 12) := box12112_17_gram224_rightRows.map Grid.ofRows
private theorem box12112_17_gram224_right_eq : splitChild? row12112Orientation.signs box12112_17_gram224_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram224_right := by decide +kernel

private def box12112_17_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram224_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372))).map Grid.toRows)
private def box12112_17_gram225_run0 : Option (Grid 12) := box12112_17_gram225_run0Rows.map Grid.ofRows
private theorem box12112_17_gram225_run0_eq : (box12112_17_gram224_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372)) = box12112_17_gram225_run0 := by decide +kernel

private theorem box12112_17_gram225_run : box12112_17_gram224_left.bind (run row12112Orientation.signs 9 0xa8b5b873b563b263b372a2857283b263b372) = box12112_17_gram225_run0 :=
  box12112_17_gram225_run0_eq

private def box12112_17_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram225_run0 0 0 2 3 (29646888894187) false).map Grid.toRows)
private def box12112_17_gram225_left : Option (Grid 12) := box12112_17_gram225_leftRows.map Grid.ofRows
private theorem box12112_17_gram225_left_eq : splitChild? row12112Orientation.signs box12112_17_gram225_run0 0 0 2 3 (29646888894187) false = box12112_17_gram225_left := by decide +kernel

private def box12112_17_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram225_run0 0 0 2 3 (29646888894187) true).map Grid.toRows)
private def box12112_17_gram225_right : Option (Grid 12) := box12112_17_gram225_rightRows.map Grid.ofRows
private theorem box12112_17_gram225_right_eq : splitChild? row12112Orientation.signs box12112_17_gram225_run0 0 0 2 3 (29646888894187) true = box12112_17_gram225_right := by decide +kernel

private def box12112_17_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram225_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b03250322130))).map Grid.toRows)
private def box12112_17_gram226_run0 : Option (Grid 12) := box12112_17_gram226_run0Rows.map Grid.ofRows
private theorem box12112_17_gram226_run0_eq : (box12112_17_gram225_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b03250322130)) = box12112_17_gram226_run0 := by decide +kernel

private def box12112_17_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram226_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432))).map Grid.toRows)
private def box12112_17_gram226_run32 : Option (Grid 12) := box12112_17_gram226_run32Rows.map Grid.ofRows
private theorem box12112_17_gram226_run32_eq : (box12112_17_gram226_run0.bind (run row12112Orientation.signs 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432)) = box12112_17_gram226_run32 := by decide +kernel

private theorem box12112_17_gram226_run : box12112_17_gram225_left.bind (run row12112Orientation.signs 46 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b03250322130) = box12112_17_gram226_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b03250322130 box12112_17_gram226_run0_eq (box12112_17_gram226_run32_eq)

def box12112_17_gram226 : Tree 12 := .close 46 0x51baa1b8a187a8b5a7b5b1a4b873b563b372a152b83275326532b432b1328132713251324251a721a150421054baa2b8a0b8a8b5a0857283b873b563b26381635163b0635382b37280625062b8328632653271326132b03250322130
private theorem box12112_17_gram226_checked : box12112_17_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram226_run (by decide +kernel)

private def box12112_17_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram225_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_17_gram227_run0 : Option (Grid 12) := box12112_17_gram227_run0Rows.map Grid.ofRows
private theorem box12112_17_gram227_run0_eq : (box12112_17_gram225_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_17_gram227_run0 := by decide +kernel

private theorem box12112_17_gram227_run : box12112_17_gram225_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_17_gram227_run0 :=
  box12112_17_gram227_run0_eq

def box12112_17_gram227 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_17_gram227_checked : box12112_17_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram227_run (by decide +kernel)

def box12112_17_gram225 : Tree 12 := .split 9 0xa8b5b873b563b263b372a2857283b263b372 2 3 (29646888894187) box12112_17_gram226 box12112_17_gram227
private theorem box12112_17_gram225_checked : box12112_17_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram225_run box12112_17_gram225_left_eq box12112_17_gram225_right_eq box12112_17_gram226_checked box12112_17_gram227_checked

private def box12112_17_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram224_right.bind (run row12112Orientation.signs 31 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a365b873b563b2635163b372b83275326532813271325386a8b57283b873b563b26381635382b372b8328632))).map Grid.toRows)
private def box12112_17_gram228_run0 : Option (Grid 12) := box12112_17_gram228_run0Rows.map Grid.ofRows
private theorem box12112_17_gram228_run0_eq : (box12112_17_gram224_right.bind (run row12112Orientation.signs 31 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a365b873b563b2635163b372b83275326532813271325386a8b57283b873b563b26381635382b372b8328632)) = box12112_17_gram228_run0 := by decide +kernel

private theorem box12112_17_gram228_run : box12112_17_gram224_right.bind (run row12112Orientation.signs 31 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a365b873b563b2635163b372b83275326532813271325386a8b57283b873b563b26381635382b372b8328632) = box12112_17_gram228_run0 :=
  box12112_17_gram228_run0_eq

def box12112_17_gram228 : Tree 12 := .close 31 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a365b873b563b2635163b372b83275326532813271325386a8b57283b873b563b26381635382b372b8328632
private theorem box12112_17_gram228_checked : box12112_17_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram228_run (by decide +kernel)

def box12112_17_gram224 : Tree 12 := .split 15 0xb263b3727285b165b263b37275327285753272857563b263516365326132 2 8 (-149506922515528) box12112_17_gram225 box12112_17_gram228
private theorem box12112_17_gram224_checked : box12112_17_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram224_run box12112_17_gram224_left_eq box12112_17_gram224_right_eq box12112_17_gram225_checked box12112_17_gram228_checked

def box12112_17_gram218 : Tree 12 := .split 5 0x76837283865265322130 3 6 (4418503317507) box12112_17_gram219 box12112_17_gram224
private theorem box12112_17_gram218_checked : box12112_17_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram218_run box12112_17_gram218_left_eq box12112_17_gram218_right_eq box12112_17_gram219_checked box12112_17_gram224_checked

private def box12112_17_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram217_right.bind (run row12112Orientation.signs 21 0x728575327285753271327285753272857532728575217285503275217283506386526532513260322130))).map Grid.toRows)
private def box12112_17_gram229_run0 : Option (Grid 12) := box12112_17_gram229_run0Rows.map Grid.ofRows
private theorem box12112_17_gram229_run0_eq : (box12112_17_gram217_right.bind (run row12112Orientation.signs 21 0x728575327285753271327285753272857532728575217285503275217283506386526532513260322130)) = box12112_17_gram229_run0 := by decide +kernel

private theorem box12112_17_gram229_run : box12112_17_gram217_right.bind (run row12112Orientation.signs 21 0x728575327285753271327285753272857532728575217285503275217283506386526532513260322130) = box12112_17_gram229_run0 :=
  box12112_17_gram229_run0_eq

private def box12112_17_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram229_run0 0 0 3 6 (4418503317507) false).map Grid.toRows)
private def box12112_17_gram229_left : Option (Grid 12) := box12112_17_gram229_leftRows.map Grid.ofRows
private theorem box12112_17_gram229_left_eq : splitChild? row12112Orientation.signs box12112_17_gram229_run0 0 0 3 6 (4418503317507) false = box12112_17_gram229_left := by decide +kernel

private def box12112_17_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram229_run0 0 0 3 6 (4418503317507) true).map Grid.toRows)
private def box12112_17_gram229_right : Option (Grid 12) := box12112_17_gram229_rightRows.map Grid.ofRows
private theorem box12112_17_gram229_right_eq : splitChild? row12112Orientation.signs box12112_17_gram229_run0 0 0 3 6 (4418503317507) true = box12112_17_gram229_right := by decide +kernel

private def box12112_17_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram229_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271))).map Grid.toRows)
private def box12112_17_gram230_run0 : Option (Grid 12) := box12112_17_gram230_run0Rows.map Grid.ofRows
private theorem box12112_17_gram230_run0_eq : (box12112_17_gram229_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271)) = box12112_17_gram230_run0 := by decide +kernel

private theorem box12112_17_gram230_run : box12112_17_gram229_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271) = box12112_17_gram230_run0 :=
  box12112_17_gram230_run0_eq

private def box12112_17_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram230_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram230_left : Option (Grid 12) := box12112_17_gram230_leftRows.map Grid.ofRows
private theorem box12112_17_gram230_left_eq : splitChild? row12112Orientation.signs box12112_17_gram230_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram230_left := by decide +kernel

private def box12112_17_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram230_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram230_right : Option (Grid 12) := box12112_17_gram230_rightRows.map Grid.ofRows
private theorem box12112_17_gram230_right_eq : splitChild? row12112Orientation.signs box12112_17_gram230_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram230_right := by decide +kernel

private def box12112_17_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram230_left.bind (run row12112Orientation.signs 32 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b37284918690648090869183b2638163b37293624031869092868673b263b3727632849143919271907172859183b26393629062753271327032b38792867283b8638152805286328132))).map Grid.toRows)
private def box12112_17_gram231_run0 : Option (Grid 12) := box12112_17_gram231_run0Rows.map Grid.ofRows
private theorem box12112_17_gram231_run0_eq : (box12112_17_gram230_left.bind (run row12112Orientation.signs 32 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b37284918690648090869183b2638163b37293624031869092868673b263b3727632849143919271907172859183b26393629062753271327032b38792867283b8638152805286328132)) = box12112_17_gram231_run0 := by decide +kernel

private def box12112_17_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram231_run0.bind (run row12112Orientation.signs 21 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b3728491869064809086))).map Grid.toRows)
private def box12112_17_gram231_run32 : Option (Grid 12) := box12112_17_gram231_run32Rows.map Grid.ofRows
private theorem box12112_17_gram231_run32_eq : (box12112_17_gram231_run0.bind (run row12112Orientation.signs 21 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b3728491869064809086)) = box12112_17_gram231_run32 := by decide +kernel

private theorem box12112_17_gram231_run : box12112_17_gram230_left.bind (run row12112Orientation.signs 53 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b37284918690648090869183b2638163b37293624031869092868673b263b3727632849143919271907172859183b26393629062753271327032b38792867283b8638152805286328132) = box12112_17_gram231_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b37284918690648090869183b2638163b37293624031869092868673b263b3727632849143919271907172859183b26393629062753271327032b38792867283b8638152805286328132 box12112_17_gram231_run0_eq (box12112_17_gram231_run32_eq)

def box12112_17_gram231 : Tree 12 := .close 53 0x206464b342b3b4634263b372b4326481432184904296819692869086b2638163b37284918690648090869183b2638163b37293624031869092868673b263b3727632849143919271907172859183b26393629062753271327032b38792867283b8638152805286328132
private theorem box12112_17_gram231_checked : box12112_17_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram231_run (by decide +kernel)

private def box12112_17_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram230_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a0515031532151bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a194728391838132))).map Grid.toRows)
private def box12112_17_gram232_run0 : Option (Grid 12) := box12112_17_gram232_run0Rows.map Grid.ofRows
private theorem box12112_17_gram232_run0_eq : (box12112_17_gram230_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a0515031532151bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a194728391838132)) = box12112_17_gram232_run0 := by decide +kernel

private theorem box12112_17_gram232_run : box12112_17_gram230_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a0515031532151bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a194728391838132) = box12112_17_gram232_run0 :=
  box12112_17_gram232_run0_eq

def box12112_17_gram232 : Tree 12 := .close 29 0xa0525032a2b1a0515031532151bab1a5a152a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b372b263b372a194728391838132
private theorem box12112_17_gram232_checked : box12112_17_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram232_run (by decide +kernel)

def box12112_17_gram230 : Tree 12 := .split 7 0xb2639362b1626532613260329271 2 8 (-149506922515528) box12112_17_gram231 box12112_17_gram232
private theorem box12112_17_gram230_checked : box12112_17_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram230_run box12112_17_gram230_left_eq box12112_17_gram230_right_eq box12112_17_gram231_checked box12112_17_gram232_checked

private def box12112_17_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram229_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b165b2636532))).map Grid.toRows)
private def box12112_17_gram233_run0 : Option (Grid 12) := box12112_17_gram233_run0Rows.map Grid.ofRows
private theorem box12112_17_gram233_run0_eq : (box12112_17_gram229_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b165b2636532)) = box12112_17_gram233_run0 := by decide +kernel

private theorem box12112_17_gram233_run : box12112_17_gram229_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b165b2636532) = box12112_17_gram233_run0 :=
  box12112_17_gram233_run0_eq

private def box12112_17_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram233_run0 0 0 2 8 (-149506922515528) false).map Grid.toRows)
private def box12112_17_gram233_left : Option (Grid 12) := box12112_17_gram233_leftRows.map Grid.ofRows
private theorem box12112_17_gram233_left_eq : splitChild? row12112Orientation.signs box12112_17_gram233_run0 0 0 2 8 (-149506922515528) false = box12112_17_gram233_left := by decide +kernel

private def box12112_17_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram233_run0 0 0 2 8 (-149506922515528) true).map Grid.toRows)
private def box12112_17_gram233_right : Option (Grid 12) := box12112_17_gram233_rightRows.map Grid.ofRows
private theorem box12112_17_gram233_right_eq : splitChild? row12112Orientation.signs box12112_17_gram233_run0 0 0 2 8 (-149506922515528) true = box12112_17_gram233_right := by decide +kernel

private def box12112_17_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram233_left.bind (run row12112Orientation.signs 13 0xa0525032a2b1a051532151bab1a5a1949183b5635082b1328132))).map Grid.toRows)
private def box12112_17_gram234_run0 : Option (Grid 12) := box12112_17_gram234_run0Rows.map Grid.ofRows
private theorem box12112_17_gram234_run0_eq : (box12112_17_gram233_left.bind (run row12112Orientation.signs 13 0xa0525032a2b1a051532151bab1a5a1949183b5635082b1328132)) = box12112_17_gram234_run0 := by decide +kernel

private theorem box12112_17_gram234_run : box12112_17_gram233_left.bind (run row12112Orientation.signs 13 0xa0525032a2b1a051532151bab1a5a1949183b5635082b1328132) = box12112_17_gram234_run0 :=
  box12112_17_gram234_run0_eq

def box12112_17_gram234 : Tree 12 := .close 13 0xa0525032a2b1a051532151bab1a5a1949183b5635082b1328132
private theorem box12112_17_gram234_checked : box12112_17_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram234_run (by decide +kernel)

private def box12112_17_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram233_right.bind (run row12112Orientation.signs 28 0x5231532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172839183b263b3728132))).map Grid.toRows)
private def box12112_17_gram235_run0 : Option (Grid 12) := box12112_17_gram235_run0Rows.map Grid.ofRows
private theorem box12112_17_gram235_run0_eq : (box12112_17_gram233_right.bind (run row12112Orientation.signs 28 0x5231532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172839183b263b3728132)) = box12112_17_gram235_run0 := by decide +kernel

private theorem box12112_17_gram235_run : box12112_17_gram233_right.bind (run row12112Orientation.signs 28 0x5231532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172839183b263b3728132) = box12112_17_gram235_run0 :=
  box12112_17_gram235_run0_eq

def box12112_17_gram235 : Tree 12 := .close 28 0x5231532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b3729362b1327132927172839183b263b3728132
private theorem box12112_17_gram235_checked : box12112_17_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram235_run (by decide +kernel)

def box12112_17_gram233 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b165b2636532 2 8 (-149506922515528) box12112_17_gram234 box12112_17_gram235
private theorem box12112_17_gram233_checked : box12112_17_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram233_run box12112_17_gram233_left_eq box12112_17_gram233_right_eq box12112_17_gram234_checked box12112_17_gram235_checked

def box12112_17_gram229 : Tree 12 := .split 21 0x728575327285753271327285753272857532728575217285503275217283506386526532513260322130 3 6 (4418503317507) box12112_17_gram230 box12112_17_gram233
private theorem box12112_17_gram229_checked : box12112_17_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram229_run box12112_17_gram229_left_eq box12112_17_gram229_right_eq box12112_17_gram230_checked box12112_17_gram233_checked

def box12112_17_gram217 : Tree 12 := .split 1 0xa285 2 3 (36519799600684) box12112_17_gram218 box12112_17_gram229
private theorem box12112_17_gram217_checked : box12112_17_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram217_run box12112_17_gram217_left_eq box12112_17_gram217_right_eq box12112_17_gram218_checked box12112_17_gram229_checked

private def box12112_17_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram216_right.bind (run row12112Orientation.signs 2 0x76838652))).map Grid.toRows)
private def box12112_17_gram236_run0 : Option (Grid 12) := box12112_17_gram236_run0Rows.map Grid.ofRows
private theorem box12112_17_gram236_run0_eq : (box12112_17_gram216_right.bind (run row12112Orientation.signs 2 0x76838652)) = box12112_17_gram236_run0 := by decide +kernel

private theorem box12112_17_gram236_run : box12112_17_gram216_right.bind (run row12112Orientation.signs 2 0x76838652) = box12112_17_gram236_run0 :=
  box12112_17_gram236_run0_eq

private def box12112_17_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram236_run0 0 0 2 3 (36519799600684) false).map Grid.toRows)
private def box12112_17_gram236_left : Option (Grid 12) := box12112_17_gram236_leftRows.map Grid.ofRows
private theorem box12112_17_gram236_left_eq : splitChild? row12112Orientation.signs box12112_17_gram236_run0 0 0 2 3 (36519799600684) false = box12112_17_gram236_left := by decide +kernel

private def box12112_17_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram236_run0 0 0 2 3 (36519799600684) true).map Grid.toRows)
private def box12112_17_gram236_right : Option (Grid 12) := box12112_17_gram236_rightRows.map Grid.ofRows
private theorem box12112_17_gram236_right_eq : splitChild? row12112Orientation.signs box12112_17_gram236_run0 0 0 2 3 (36519799600684) true = box12112_17_gram236_right := by decide +kernel

private def box12112_17_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram236_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b5635163a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b165b2635163b372b2767683728372638163863261322130))).map Grid.toRows)
private def box12112_17_gram237_run0 : Option (Grid 12) := box12112_17_gram237_run0Rows.map Grid.ofRows
private theorem box12112_17_gram237_run0_eq : (box12112_17_gram236_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b5635163a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b165b2635163b372b2767683728372638163863261322130)) = box12112_17_gram237_run0 := by decide +kernel

private theorem box12112_17_gram237_run : box12112_17_gram236_left.bind (run row12112Orientation.signs 31 0x51baa1b8a8b5b1a5b5635163a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b165b2635163b372b2767683728372638163863261322130) = box12112_17_gram237_run0 :=
  box12112_17_gram237_run0_eq

def box12112_17_gram237 : Tree 12 := .close 31 0x51baa1b8a8b5b1a5b5635163a1526532b1325132a2b85386a8b5b873b563b263b372b8326532b165b2635163b372b2767683728372638163863261322130
private theorem box12112_17_gram237_checked : box12112_17_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram237_run (by decide +kernel)

private def box12112_17_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram236_right.bind (run row12112Orientation.signs 32 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386b1a5b563b263b372a1526532b1325132a2b85386a8b5a285b873b563b263b372b83265325386b263b372b263b372b276768372837263b1628632653261322130))).map Grid.toRows)
private def box12112_17_gram238_run0 : Option (Grid 12) := box12112_17_gram238_run0Rows.map Grid.ofRows
private theorem box12112_17_gram238_run0_eq : (box12112_17_gram236_right.bind (run row12112Orientation.signs 32 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386b1a5b563b263b372a1526532b1325132a2b85386a8b5a285b873b563b263b372b83265325386b263b372b263b372b276768372837263b1628632653261322130)) = box12112_17_gram238_run0 := by decide +kernel

private def box12112_17_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram238_run0.bind (run row12112Orientation.signs 14 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386))).map Grid.toRows)
private def box12112_17_gram238_run32 : Option (Grid 12) := box12112_17_gram238_run32Rows.map Grid.ofRows
private theorem box12112_17_gram238_run32_eq : (box12112_17_gram238_run0.bind (run row12112Orientation.signs 14 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386)) = box12112_17_gram238_run32 := by decide +kernel

private theorem box12112_17_gram238_run : box12112_17_gram236_right.bind (run row12112Orientation.signs 46 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386b1a5b563b263b372a1526532b1325132a2b85386a8b5a285b873b563b263b372b83265325386b263b372b263b372b276768372837263b1628632653261322130) = box12112_17_gram238_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386b1a5b563b263b372a1526532b1325132a2b85386a8b5a285b873b563b263b372b83265325386b263b372b263b372b276768372837263b1628632653261322130 box12112_17_gram238_run0_eq (box12112_17_gram238_run32_eq)

def box12112_17_gram238 : Tree 12 := .close 46 0xb1a5b563532151baa152a2b1b1a5b563a1526532b1325132a2b15386b1a5b563b263b372a1526532b1325132a2b85386a8b5a285b873b563b263b372b83265325386b263b372b263b372b276768372837263b1628632653261322130
private theorem box12112_17_gram238_checked : box12112_17_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram238_run (by decide +kernel)

def box12112_17_gram236 : Tree 12 := .split 2 0x76838652 2 3 (36519799600684) box12112_17_gram237 box12112_17_gram238
private theorem box12112_17_gram236_checked : box12112_17_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram236_run box12112_17_gram236_left_eq box12112_17_gram236_right_eq box12112_17_gram237_checked box12112_17_gram238_checked

def box12112_17_gram216 : Tree 12 := .split 3 0x516265326132 2 8 (-137985745758452) box12112_17_gram217 box12112_17_gram236
theorem box12112_17_gram216_checked : box12112_17_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram216_run box12112_17_gram216_left_eq box12112_17_gram216_right_eq box12112_17_gram217_checked box12112_17_gram236_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

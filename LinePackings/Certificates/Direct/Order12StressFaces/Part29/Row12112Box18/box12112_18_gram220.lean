module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram184_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_18_gram220_run0 : Option (Grid 12) := box12112_18_gram220_run0Rows.map Grid.ofRows
private theorem box12112_18_gram220_run0_eq : (box12112_18_gram184_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_18_gram220_run0 := by decide +kernel

private theorem box12112_18_gram220_run : box12112_18_gram184_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_18_gram220_run0 :=
  box12112_18_gram220_run0_eq

private def box12112_18_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram220_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram220_left : Option (Grid 12) := box12112_18_gram220_leftRows.map Grid.ofRows
private theorem box12112_18_gram220_left_eq : splitChild? row12112Orientation.signs box12112_18_gram220_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram220_left := by decide +kernel

private def box12112_18_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram220_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram220_right : Option (Grid 12) := box12112_18_gram220_rightRows.map Grid.ofRows
private theorem box12112_18_gram220_right_eq : splitChild? row12112Orientation.signs box12112_18_gram220_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram220_right := by decide +kernel

private theorem box12112_18_gram221_run : box12112_18_gram220_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram220_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram220_left

private def box12112_18_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram220_left 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram221_left : Option (Grid 12) := box12112_18_gram221_leftRows.map Grid.ofRows
private theorem box12112_18_gram221_left_eq : splitChild? row12112Orientation.signs box12112_18_gram220_left 0 0 2 3 (36930289253690) false = box12112_18_gram221_left := by decide +kernel

private def box12112_18_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram220_left 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram221_right : Option (Grid 12) := box12112_18_gram221_rightRows.map Grid.ofRows
private theorem box12112_18_gram221_right_eq : splitChild? row12112Orientation.signs box12112_18_gram220_left 0 0 2 3 (36930289253690) true = box12112_18_gram221_right := by decide +kernel

private def box12112_18_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram221_left.bind (run row12112Orientation.signs 4 0x7283865265322130))).map Grid.toRows)
private def box12112_18_gram222_run0 : Option (Grid 12) := box12112_18_gram222_run0Rows.map Grid.ofRows
private theorem box12112_18_gram222_run0_eq : (box12112_18_gram221_left.bind (run row12112Orientation.signs 4 0x7283865265322130)) = box12112_18_gram222_run0 := by decide +kernel

private theorem box12112_18_gram222_run : box12112_18_gram221_left.bind (run row12112Orientation.signs 4 0x7283865265322130) = box12112_18_gram222_run0 :=
  box12112_18_gram222_run0_eq

private def box12112_18_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram222_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram222_left : Option (Grid 12) := box12112_18_gram222_leftRows.map Grid.ofRows
private theorem box12112_18_gram222_left_eq : splitChild? row12112Orientation.signs box12112_18_gram222_run0 0 0 3 6 (4846927394696) false = box12112_18_gram222_left := by decide +kernel

private def box12112_18_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram222_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram222_right : Option (Grid 12) := box12112_18_gram222_rightRows.map Grid.ofRows
private theorem box12112_18_gram222_right_eq : splitChild? row12112Orientation.signs box12112_18_gram222_run0 0 0 3 6 (4846927394696) true = box12112_18_gram222_right := by decide +kernel

private def box12112_18_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram222_left.bind (run row12112Orientation.signs 4 0x7285756376326132))).map Grid.toRows)
private def box12112_18_gram223_run0 : Option (Grid 12) := box12112_18_gram223_run0Rows.map Grid.ofRows
private theorem box12112_18_gram223_run0_eq : (box12112_18_gram222_left.bind (run row12112Orientation.signs 4 0x7285756376326132)) = box12112_18_gram223_run0 := by decide +kernel

private theorem box12112_18_gram223_run : box12112_18_gram222_left.bind (run row12112Orientation.signs 4 0x7285756376326132) = box12112_18_gram223_run0 :=
  box12112_18_gram223_run0_eq

private def box12112_18_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram223_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram223_left : Option (Grid 12) := box12112_18_gram223_leftRows.map Grid.ofRows
private theorem box12112_18_gram223_left_eq : splitChild? row12112Orientation.signs box12112_18_gram223_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram223_left := by decide +kernel

private def box12112_18_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram223_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram223_right : Option (Grid 12) := box12112_18_gram223_rightRows.map Grid.ofRows
private theorem box12112_18_gram223_right_eq : splitChild? row12112Orientation.signs box12112_18_gram223_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram223_right := by decide +kernel

private def box12112_18_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram223_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b165b263753272857532a2857283))).map Grid.toRows)
private def box12112_18_gram224_run0 : Option (Grid 12) := box12112_18_gram224_run0Rows.map Grid.ofRows
private theorem box12112_18_gram224_run0_eq : (box12112_18_gram223_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b165b263753272857532a2857283)) = box12112_18_gram224_run0 := by decide +kernel

private theorem box12112_18_gram224_run : box12112_18_gram223_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b3727285b165b263753272857532a2857283) = box12112_18_gram224_run0 :=
  box12112_18_gram224_run0_eq

private def box12112_18_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram224_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram224_left : Option (Grid 12) := box12112_18_gram224_leftRows.map Grid.ofRows
private theorem box12112_18_gram224_left_eq : splitChild? row12112Orientation.signs box12112_18_gram224_run0 0 0 2 3 (30123848057802) false = box12112_18_gram224_left := by decide +kernel

private def box12112_18_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram224_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram224_right : Option (Grid 12) := box12112_18_gram224_rightRows.map Grid.ofRows
private theorem box12112_18_gram224_right_eq : splitChild? row12112Orientation.signs box12112_18_gram224_run0 0 0 2 3 (30123848057802) true = box12112_18_gram224_right := by decide +kernel

private def box12112_18_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram224_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a1504310a0b8a8b5a3b5a085b873b563b06343b2b3725062b83242514051421054baa3b6a8b57283b873b563b26351635382b372653261328032603250322130))).map Grid.toRows)
private def box12112_18_gram225_run0 : Option (Grid 12) := box12112_18_gram225_run0Rows.map Grid.ofRows
private theorem box12112_18_gram225_run0_eq : (box12112_18_gram224_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341a1504310a0b8a8b5a3b5a085b873b563b06343b2b3725062b83242514051421054baa3b6a8b57283b873b563b26351635382b372653261328032603250322130)) = box12112_18_gram225_run0 := by decide +kernel

private def box12112_18_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram225_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341))).map Grid.toRows)
private def box12112_18_gram225_run32 : Option (Grid 12) := box12112_18_gram225_run32Rows.map Grid.ofRows
private theorem box12112_18_gram225_run32_eq : (box12112_18_gram225_run0.bind (run row12112Orientation.signs 5 0xb1a4b432b132a132a341)) = box12112_18_gram225_run32 := by decide +kernel

private theorem box12112_18_gram225_run : box12112_18_gram224_left.bind (run row12112Orientation.signs 37 0xb1a4b432b132a132a341a1504310a0b8a8b5a3b5a085b873b563b06343b2b3725062b83242514051421054baa3b6a8b57283b873b563b26351635382b372653261328032603250322130) = box12112_18_gram225_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4b432b132a132a341a1504310a0b8a8b5a3b5a085b873b563b06343b2b3725062b83242514051421054baa3b6a8b57283b873b563b26351635382b372653261328032603250322130 box12112_18_gram225_run0_eq (box12112_18_gram225_run32_eq)

def box12112_18_gram225 : Tree 12 := .close 37 0xb1a4b432b132a132a341a1504310a0b8a8b5a3b5a085b873b563b06343b2b3725062b83242514051421054baa3b6a8b57283b873b563b26351635382b372653261328032603250322130
private theorem box12112_18_gram225_checked : box12112_18_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram225_run (by decide +kernel)

private def box12112_18_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_18_gram226_run0 : Option (Grid 12) := box12112_18_gram226_run0Rows.map Grid.ofRows
private theorem box12112_18_gram226_run0_eq : (box12112_18_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_18_gram226_run0 := by decide +kernel

private theorem box12112_18_gram226_run : box12112_18_gram224_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_18_gram226_run0 :=
  box12112_18_gram226_run0_eq

def box12112_18_gram226 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_18_gram226_checked : box12112_18_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram226_run (by decide +kernel)

def box12112_18_gram224 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b3727285b165b263753272857532a2857283 2 3 (30123848057802) box12112_18_gram225 box12112_18_gram226
private theorem box12112_18_gram224_checked : box12112_18_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram223_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram224_run box12112_18_gram224_left_eq box12112_18_gram224_right_eq box12112_18_gram225_checked box12112_18_gram226_checked

private def box12112_18_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram223_right.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5b873b5635163b372a1526532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b27676837283816353828632))).map Grid.toRows)
private def box12112_18_gram227_run0 : Option (Grid 12) := box12112_18_gram227_run0Rows.map Grid.ofRows
private theorem box12112_18_gram227_run0_eq : (box12112_18_gram223_right.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5b873b5635163b372a1526532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b27676837283816353828632)) = box12112_18_gram227_run0 := by decide +kernel

private theorem box12112_18_gram227_run : box12112_18_gram223_right.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5b873b5635163b372a1526532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b27676837283816353828632) = box12112_18_gram227_run0 :=
  box12112_18_gram227_run0_eq

def box12112_18_gram227 : Tree 12 := .close 30 0x51baa1b8a8b5b1a5b873b5635163b372a1526532b1325132a2b85386a8b5b873b863b563b2635163b372b263b163b372b27676837283816353828632
private theorem box12112_18_gram227_checked : box12112_18_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram227_run (by decide +kernel)

def box12112_18_gram223 : Tree 12 := .split 4 0x7285756376326132 2 8 (-149803737569231) box12112_18_gram224 box12112_18_gram227
private theorem box12112_18_gram223_checked : box12112_18_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram223_run box12112_18_gram223_left_eq box12112_18_gram223_right_eq box12112_18_gram224_checked box12112_18_gram227_checked

private def box12112_18_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram222_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b263b165768365326132))).map Grid.toRows)
private def box12112_18_gram228_run0 : Option (Grid 12) := box12112_18_gram228_run0Rows.map Grid.ofRows
private theorem box12112_18_gram228_run0_eq : (box12112_18_gram222_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b263b165768365326132)) = box12112_18_gram228_run0 := by decide +kernel

private theorem box12112_18_gram228_run : box12112_18_gram222_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b37272857563b263b165768365326132) = box12112_18_gram228_run0 :=
  box12112_18_gram228_run0_eq

private def box12112_18_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram228_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram228_left : Option (Grid 12) := box12112_18_gram228_leftRows.map Grid.ofRows
private theorem box12112_18_gram228_left_eq : splitChild? row12112Orientation.signs box12112_18_gram228_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram228_left := by decide +kernel

private def box12112_18_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram228_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram228_right : Option (Grid 12) := box12112_18_gram228_rightRows.map Grid.ofRows
private theorem box12112_18_gram228_right_eq : splitChild? row12112Orientation.signs box12112_18_gram228_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram228_right := by decide +kernel

private def box12112_18_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram228_left.bind (run row12112Orientation.signs 11 0xb372a8b5b873b563b263b3727285b263b37275327283))).map Grid.toRows)
private def box12112_18_gram229_run0 : Option (Grid 12) := box12112_18_gram229_run0Rows.map Grid.ofRows
private theorem box12112_18_gram229_run0_eq : (box12112_18_gram228_left.bind (run row12112Orientation.signs 11 0xb372a8b5b873b563b263b3727285b263b37275327283)) = box12112_18_gram229_run0 := by decide +kernel

private theorem box12112_18_gram229_run : box12112_18_gram228_left.bind (run row12112Orientation.signs 11 0xb372a8b5b873b563b263b3727285b263b37275327283) = box12112_18_gram229_run0 :=
  box12112_18_gram229_run0_eq

private def box12112_18_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram229_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram229_left : Option (Grid 12) := box12112_18_gram229_leftRows.map Grid.ofRows
private theorem box12112_18_gram229_left_eq : splitChild? row12112Orientation.signs box12112_18_gram229_run0 0 0 2 3 (30123848057802) false = box12112_18_gram229_left := by decide +kernel

private def box12112_18_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram229_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram229_right : Option (Grid 12) := box12112_18_gram229_rightRows.map Grid.ofRows
private theorem box12112_18_gram229_right_eq : splitChild? row12112Orientation.signs box12112_18_gram229_run0 0 0 2 3 (30123848057802) true = box12112_18_gram229_right := by decide +kernel

private def box12112_18_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram229_left.bind (run row12112Orientation.signs 32 0xb1a4b432b1324231a1504310a0b8a8b5b873b563b263b06343b2b3725062b83265325132b03242514051421054baa0857283b563b26351635382b37250626132803250322130))).map Grid.toRows)
private def box12112_18_gram230_run0 : Option (Grid 12) := box12112_18_gram230_run0Rows.map Grid.ofRows
private theorem box12112_18_gram230_run0_eq : (box12112_18_gram229_left.bind (run row12112Orientation.signs 32 0xb1a4b432b1324231a1504310a0b8a8b5b873b563b263b06343b2b3725062b83265325132b03242514051421054baa0857283b563b26351635382b37250626132803250322130)) = box12112_18_gram230_run0 := by decide +kernel

private def box12112_18_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram230_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132))).map Grid.toRows)
private def box12112_18_gram230_run32 : Option (Grid 12) := box12112_18_gram230_run32Rows.map Grid.ofRows
private theorem box12112_18_gram230_run32_eq : (box12112_18_gram230_run0.bind (run row12112Orientation.signs 3 0xb1a4b432b132)) = box12112_18_gram230_run32 := by decide +kernel

private theorem box12112_18_gram230_run : box12112_18_gram229_left.bind (run row12112Orientation.signs 35 0xb1a4b432b1324231a1504310a0b8a8b5b873b563b263b06343b2b3725062b83265325132b03242514051421054baa0857283b563b26351635382b37250626132803250322130) = box12112_18_gram230_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4b432b1324231a1504310a0b8a8b5b873b563b263b06343b2b3725062b83265325132b03242514051421054baa0857283b563b26351635382b37250626132803250322130 box12112_18_gram230_run0_eq (box12112_18_gram230_run32_eq)

def box12112_18_gram230 : Tree 12 := .close 35 0xb1a4b432b1324231a1504310a0b8a8b5b873b563b263b06343b2b3725062b83265325132b03242514051421054baa0857283b563b26351635382b37250626132803250322130
private theorem box12112_18_gram230_checked : box12112_18_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram230_run (by decide +kernel)

private def box12112_18_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram229_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_18_gram231_run0 : Option (Grid 12) := box12112_18_gram231_run0Rows.map Grid.ofRows
private theorem box12112_18_gram231_run0_eq : (box12112_18_gram229_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_18_gram231_run0 := by decide +kernel

private theorem box12112_18_gram231_run : box12112_18_gram229_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_18_gram231_run0 :=
  box12112_18_gram231_run0_eq

def box12112_18_gram231 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_18_gram231_checked : box12112_18_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram231_run (by decide +kernel)

def box12112_18_gram229 : Tree 12 := .split 11 0xb372a8b5b873b563b263b3727285b263b37275327283 2 3 (30123848057802) box12112_18_gram230 box12112_18_gram231
private theorem box12112_18_gram229_checked : box12112_18_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram229_run box12112_18_gram229_left_eq box12112_18_gram229_right_eq box12112_18_gram230_checked box12112_18_gram231_checked

private def box12112_18_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram228_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5a152b132a2b8a8b5b873b863b563b2635163b372653253867283b2638163b3728632))).map Grid.toRows)
private def box12112_18_gram232_run0 : Option (Grid 12) := box12112_18_gram232_run0Rows.map Grid.ofRows
private theorem box12112_18_gram232_run0_eq : (box12112_18_gram228_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5a152b132a2b8a8b5b873b863b563b2635163b372653253867283b2638163b3728632)) = box12112_18_gram232_run0 := by decide +kernel

private theorem box12112_18_gram232_run : box12112_18_gram228_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5a152b132a2b8a8b5b873b863b563b2635163b372653253867283b2638163b3728632) = box12112_18_gram232_run0 :=
  box12112_18_gram232_run0_eq

def box12112_18_gram232 : Tree 12 := .close 20 0x51baa1b8b1a5a152b132a2b8a8b5b873b863b563b2635163b372653253867283b2638163b3728632
private theorem box12112_18_gram232_checked : box12112_18_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram232_run (by decide +kernel)

def box12112_18_gram228 : Tree 12 := .split 13 0xb263b372b263b372b263b37272857563b263b165768365326132 2 8 (-149803737569231) box12112_18_gram229 box12112_18_gram232
private theorem box12112_18_gram228_checked : box12112_18_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram228_run box12112_18_gram228_left_eq box12112_18_gram228_right_eq box12112_18_gram229_checked box12112_18_gram232_checked

def box12112_18_gram222 : Tree 12 := .split 4 0x7283865265322130 3 6 (4846927394696) box12112_18_gram223 box12112_18_gram228
private theorem box12112_18_gram222_checked : box12112_18_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram222_run box12112_18_gram222_left_eq box12112_18_gram222_right_eq box12112_18_gram223_checked box12112_18_gram228_checked

private def box12112_18_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram221_right.bind (run row12112Orientation.signs 14 0x72857532728575327285753272857521728372638652653251322130))).map Grid.toRows)
private def box12112_18_gram233_run0 : Option (Grid 12) := box12112_18_gram233_run0Rows.map Grid.ofRows
private theorem box12112_18_gram233_run0_eq : (box12112_18_gram221_right.bind (run row12112Orientation.signs 14 0x72857532728575327285753272857521728372638652653251322130)) = box12112_18_gram233_run0 := by decide +kernel

private theorem box12112_18_gram233_run : box12112_18_gram221_right.bind (run row12112Orientation.signs 14 0x72857532728575327285753272857521728372638652653251322130) = box12112_18_gram233_run0 :=
  box12112_18_gram233_run0_eq

private def box12112_18_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram233_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram233_left : Option (Grid 12) := box12112_18_gram233_leftRows.map Grid.ofRows
private theorem box12112_18_gram233_left_eq : splitChild? row12112Orientation.signs box12112_18_gram233_run0 0 0 3 6 (4846927394696) false = box12112_18_gram233_left := by decide +kernel

private def box12112_18_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram233_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram233_right : Option (Grid 12) := box12112_18_gram233_rightRows.map Grid.ofRows
private theorem box12112_18_gram233_right_eq : splitChild? row12112Orientation.signs box12112_18_gram233_run0 0 0 3 6 (4846927394696) true = box12112_18_gram233_right := by decide +kernel

private def box12112_18_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram233_left.bind (run row12112Orientation.signs 7 0x503250639362b162613260329271))).map Grid.toRows)
private def box12112_18_gram234_run0 : Option (Grid 12) := box12112_18_gram234_run0Rows.map Grid.ofRows
private theorem box12112_18_gram234_run0_eq : (box12112_18_gram233_left.bind (run row12112Orientation.signs 7 0x503250639362b162613260329271)) = box12112_18_gram234_run0 := by decide +kernel

private theorem box12112_18_gram234_run : box12112_18_gram233_left.bind (run row12112Orientation.signs 7 0x503250639362b162613260329271) = box12112_18_gram234_run0 :=
  box12112_18_gram234_run0_eq

private def box12112_18_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram234_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram234_left : Option (Grid 12) := box12112_18_gram234_leftRows.map Grid.ofRows
private theorem box12112_18_gram234_left_eq : splitChild? row12112Orientation.signs box12112_18_gram234_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram234_left := by decide +kernel

private def box12112_18_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram234_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram234_right : Option (Grid 12) := box12112_18_gram234_rightRows.map Grid.ofRows
private theorem box12112_18_gram234_right_eq : splitChild? row12112Orientation.signs box12112_18_gram234_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram234_right := by decide +kernel

private def box12112_18_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram234_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086b2638163b3729271907140318690b263b3727132703284914391907172859183b263936290627532713270329271b387928672839183b8638152805286328132))).map Grid.toRows)
private def box12112_18_gram235_run0 : Option (Grid 12) := box12112_18_gram235_run0Rows.map Grid.ofRows
private theorem box12112_18_gram235_run0_eq : (box12112_18_gram234_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086b2638163b3729271907140318690b263b3727132703284914391907172859183b263936290627532713270329271b387928672839183b8638152805286328132)) = box12112_18_gram235_run0 := by decide +kernel

private def box12112_18_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram235_run0.bind (run row12112Orientation.signs 21 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086))).map Grid.toRows)
private def box12112_18_gram235_run32 : Option (Grid 12) := box12112_18_gram235_run32Rows.map Grid.ofRows
private theorem box12112_18_gram235_run32_eq : (box12112_18_gram235_run0.bind (run row12112Orientation.signs 21 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086)) = box12112_18_gram235_run32 := by decide +kernel

private theorem box12112_18_gram235_run : box12112_18_gram234_left.bind (run row12112Orientation.signs 53 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086b2638163b3729271907140318690b263b3727132703284914391907172859183b263936290627532713270329271b387928672839183b8638152805286328132) = box12112_18_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086b2638163b3729271907140318690b263b3727132703284914391907172859183b263936290627532713270329271b387928672839183b8638152805286328132 box12112_18_gram235_run0_eq (box12112_18_gram235_run32_eq)

def box12112_18_gram235 : Tree 12 := .close 53 0x42b3b2634263b372648143218690421061984296819692869086b2638163b37240818690849064809086b2638163b3729271907140318690b263b3727132703284914391907172859183b263936290627532713270329271b387928672839183b8638152805286328132
private theorem box12112_18_gram235_checked : box12112_18_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram235_run (by decide +kernel)

private def box12112_18_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram234_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263))).map Grid.toRows)
private def box12112_18_gram236_run0 : Option (Grid 12) := box12112_18_gram236_run0Rows.map Grid.ofRows
private theorem box12112_18_gram236_run0_eq : (box12112_18_gram234_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263)) = box12112_18_gram236_run0 := by decide +kernel

private theorem box12112_18_gram236_run : box12112_18_gram234_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263) = box12112_18_gram236_run0 :=
  box12112_18_gram236_run0_eq

private def box12112_18_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram236_run0 0 0 2 3 (43736730449578) false).map Grid.toRows)
private def box12112_18_gram236_left : Option (Grid 12) := box12112_18_gram236_leftRows.map Grid.ofRows
private theorem box12112_18_gram236_left_eq : splitChild? row12112Orientation.signs box12112_18_gram236_run0 0 0 2 3 (43736730449578) false = box12112_18_gram236_left := by decide +kernel

private def box12112_18_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram236_run0 0 0 2 3 (43736730449578) true).map Grid.toRows)
private def box12112_18_gram236_right : Option (Grid 12) := box12112_18_gram236_rightRows.map Grid.ofRows
private theorem box12112_18_gram236_right_eq : splitChild? row12112Orientation.signs box12112_18_gram236_run0 0 0 2 3 (43736730449578) true = box12112_18_gram236_right := by decide +kernel

private def box12112_18_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram236_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130))).map Grid.toRows)
private def box12112_18_gram237_run0 : Option (Grid 12) := box12112_18_gram237_run0Rows.map Grid.ofRows
private theorem box12112_18_gram237_run0_eq : (box12112_18_gram236_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130)) = box12112_18_gram237_run0 := by decide +kernel

private theorem box12112_18_gram237_run : box12112_18_gram236_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538293626532b132813251322130) = box12112_18_gram237_run0 :=
  box12112_18_gram237_run0_eq

def box12112_18_gram237 : Tree 12 := .close 11 0xb1a5a1949183b563538293626532b132813251322130
private theorem box12112_18_gram237_checked : box12112_18_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram237_run (by decide +kernel)

private def box12112_18_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram236_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_18_gram238_run0 : Option (Grid 12) := box12112_18_gram238_run0Rows.map Grid.ofRows
private theorem box12112_18_gram238_run0_eq : (box12112_18_gram236_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130)) = box12112_18_gram238_run0 := by decide +kernel

private theorem box12112_18_gram238_run : box12112_18_gram236_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130) = box12112_18_gram238_run0 :=
  box12112_18_gram238_run0_eq

def box12112_18_gram238 : Tree 12 := .close 9 0xb1a5a1949183b5636532b132813251322130
private theorem box12112_18_gram238_checked : box12112_18_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram238_run (by decide +kernel)

def box12112_18_gram236 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3727285b263b37275327285b263 2 3 (43736730449578) box12112_18_gram237 box12112_18_gram238
private theorem box12112_18_gram236_checked : box12112_18_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram236_run box12112_18_gram236_left_eq box12112_18_gram236_right_eq box12112_18_gram237_checked box12112_18_gram238_checked

def box12112_18_gram234 : Tree 12 := .split 7 0x503250639362b162613260329271 2 8 (-149803737569231) box12112_18_gram235 box12112_18_gram236
private theorem box12112_18_gram234_checked : box12112_18_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram233_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram234_run box12112_18_gram234_left_eq box12112_18_gram234_right_eq box12112_18_gram235_checked box12112_18_gram236_checked

private def box12112_18_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram233_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362b162653261329271))).map Grid.toRows)
private def box12112_18_gram239_run0 : Option (Grid 12) := box12112_18_gram239_run0Rows.map Grid.ofRows
private theorem box12112_18_gram239_run0_eq : (box12112_18_gram233_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362b162653261329271)) = box12112_18_gram239_run0 := by decide +kernel

private theorem box12112_18_gram239_run : box12112_18_gram233_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362b162653261329271) = box12112_18_gram239_run0 :=
  box12112_18_gram239_run0_eq

private def box12112_18_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram239_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram239_left : Option (Grid 12) := box12112_18_gram239_leftRows.map Grid.ofRows
private theorem box12112_18_gram239_left_eq : splitChild? row12112Orientation.signs box12112_18_gram239_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram239_left := by decide +kernel

private def box12112_18_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram239_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram239_right : Option (Grid 12) := box12112_18_gram239_rightRows.map Grid.ofRows
private theorem box12112_18_gram239_right_eq : splitChild? row12112Orientation.signs box12112_18_gram239_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram239_right := by decide +kernel

private def box12112_18_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram239_left.bind (run row12112Orientation.signs 10 0xa152a2b1a25151bab1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_18_gram240_run0 : Option (Grid 12) := box12112_18_gram240_run0Rows.map Grid.ofRows
private theorem box12112_18_gram240_run0_eq : (box12112_18_gram239_left.bind (run row12112Orientation.signs 10 0xa152a2b1a25151bab1a5a1949183b563b1328132)) = box12112_18_gram240_run0 := by decide +kernel

private theorem box12112_18_gram240_run : box12112_18_gram239_left.bind (run row12112Orientation.signs 10 0xa152a2b1a25151bab1a5a1949183b563b1328132) = box12112_18_gram240_run0 :=
  box12112_18_gram240_run0_eq

def box12112_18_gram240 : Tree 12 := .close 10 0xa152a2b1a25151bab1a5a1949183b563b1328132
private theorem box12112_18_gram240_checked : box12112_18_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram240_run (by decide +kernel)

private def box12112_18_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram239_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b132713292719183b263b37272858132))).map Grid.toRows)
private def box12112_18_gram241_run0 : Option (Grid 12) := box12112_18_gram241_run0Rows.map Grid.ofRows
private theorem box12112_18_gram241_run0_eq : (box12112_18_gram239_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b132713292719183b263b37272858132)) = box12112_18_gram241_run0 := by decide +kernel

private theorem box12112_18_gram241_run : box12112_18_gram239_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b132713292719183b263b37272858132) = box12112_18_gram241_run0 :=
  box12112_18_gram241_run0_eq

def box12112_18_gram241 : Tree 12 := .close 28 0x51bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532b132713292719183b263b37272858132
private theorem box12112_18_gram241_checked : box12112_18_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram241_run (by decide +kernel)

def box12112_18_gram239 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639362b162653261329271 2 8 (-149803737569231) box12112_18_gram240 box12112_18_gram241
private theorem box12112_18_gram239_checked : box12112_18_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram233_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram239_run box12112_18_gram239_left_eq box12112_18_gram239_right_eq box12112_18_gram240_checked box12112_18_gram241_checked

def box12112_18_gram233 : Tree 12 := .split 14 0x72857532728575327285753272857521728372638652653251322130 3 6 (4846927394696) box12112_18_gram234 box12112_18_gram239
private theorem box12112_18_gram233_checked : box12112_18_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram233_run box12112_18_gram233_left_eq box12112_18_gram233_right_eq box12112_18_gram234_checked box12112_18_gram239_checked

def box12112_18_gram221 : Tree 12 := .split 0 0x0 2 3 (36930289253690) box12112_18_gram222 box12112_18_gram233
private theorem box12112_18_gram221_checked : box12112_18_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram221_run box12112_18_gram221_left_eq box12112_18_gram221_right_eq box12112_18_gram222_checked box12112_18_gram233_checked

private def box12112_18_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram220_right.bind (run row12112Orientation.signs 2 0x76838652))).map Grid.toRows)
private def box12112_18_gram242_run0 : Option (Grid 12) := box12112_18_gram242_run0Rows.map Grid.ofRows
private theorem box12112_18_gram242_run0_eq : (box12112_18_gram220_right.bind (run row12112Orientation.signs 2 0x76838652)) = box12112_18_gram242_run0 := by decide +kernel

private theorem box12112_18_gram242_run : box12112_18_gram220_right.bind (run row12112Orientation.signs 2 0x76838652) = box12112_18_gram242_run0 :=
  box12112_18_gram242_run0_eq

private def box12112_18_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram242_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram242_left : Option (Grid 12) := box12112_18_gram242_leftRows.map Grid.ofRows
private theorem box12112_18_gram242_left_eq : splitChild? row12112Orientation.signs box12112_18_gram242_run0 0 0 2 3 (36930289253690) false = box12112_18_gram242_left := by decide +kernel

private def box12112_18_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram242_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram242_right : Option (Grid 12) := box12112_18_gram242_rightRows.map Grid.ofRows
private theorem box12112_18_gram242_right_eq : splitChild? row12112Orientation.signs box12112_18_gram242_run0 0 0 2 3 (36930289253690) true = box12112_18_gram242_right := by decide +kernel

private def box12112_18_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram242_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5635163a152b8326532b1325132a2b8b3875386a8b5b873b563b263b372b832b165b263b372b27676837283726381638632653261322130))).map Grid.toRows)
private def box12112_18_gram243_run0 : Option (Grid 12) := box12112_18_gram243_run0Rows.map Grid.ofRows
private theorem box12112_18_gram243_run0_eq : (box12112_18_gram242_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b5635163a152b8326532b1325132a2b8b3875386a8b5b873b563b263b372b832b165b263b372b27676837283726381638632653261322130)) = box12112_18_gram243_run0 := by decide +kernel

private def box12112_18_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram243_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_18_gram243_run32 : Option (Grid 12) := box12112_18_gram243_run32Rows.map Grid.ofRows
private theorem box12112_18_gram243_run32_eq : (box12112_18_gram243_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_18_gram243_run32 := by decide +kernel

private theorem box12112_18_gram243_run : box12112_18_gram242_left.bind (run row12112Orientation.signs 33 0x51baa1b8a8b5b1a5b873b5635163a152b8326532b1325132a2b8b3875386a8b5b873b563b263b372b832b165b263b372b27676837283726381638632653261322130) = box12112_18_gram243_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51baa1b8a8b5b1a5b873b5635163a152b8326532b1325132a2b8b3875386a8b5b873b563b263b372b832b165b263b372b27676837283726381638632653261322130 box12112_18_gram243_run0_eq (box12112_18_gram243_run32_eq)

def box12112_18_gram243 : Tree 12 := .close 33 0x51baa1b8a8b5b1a5b873b5635163a152b8326532b1325132a2b8b3875386a8b5b873b563b263b372b832b165b263b372b27676837283726381638632653261322130
private theorem box12112_18_gram243_checked : box12112_18_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram242_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram243_run (by decide +kernel)

private def box12112_18_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram242_right.bind (run row12112Orientation.signs 21 0xb873b372b832b263b372b263b372538676b3b263b372b263b372b26372837263b1628632653261322130))).map Grid.toRows)
private def box12112_18_gram244_run0 : Option (Grid 12) := box12112_18_gram244_run0Rows.map Grid.ofRows
private theorem box12112_18_gram244_run0_eq : (box12112_18_gram242_right.bind (run row12112Orientation.signs 21 0xb873b372b832b263b372b263b372538676b3b263b372b263b372b26372837263b1628632653261322130)) = box12112_18_gram244_run0 := by decide +kernel

private theorem box12112_18_gram244_run : box12112_18_gram242_right.bind (run row12112Orientation.signs 21 0xb873b372b832b263b372b263b372538676b3b263b372b263b372b26372837263b1628632653261322130) = box12112_18_gram244_run0 :=
  box12112_18_gram244_run0_eq

private def box12112_18_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram244_run0 0 0 3 6 (4846927394696) false).map Grid.toRows)
private def box12112_18_gram244_left : Option (Grid 12) := box12112_18_gram244_leftRows.map Grid.ofRows
private theorem box12112_18_gram244_left_eq : splitChild? row12112Orientation.signs box12112_18_gram244_run0 0 0 3 6 (4846927394696) false = box12112_18_gram244_left := by decide +kernel

private def box12112_18_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram244_run0 0 0 3 6 (4846927394696) true).map Grid.toRows)
private def box12112_18_gram244_right : Option (Grid 12) := box12112_18_gram244_rightRows.map Grid.ofRows
private theorem box12112_18_gram244_right_eq : splitChild? row12112Orientation.signs box12112_18_gram244_run0 0 0 3 6 (4846927394696) true = box12112_18_gram244_right := by decide +kernel

private def box12112_18_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram244_left.bind (run row12112Orientation.signs 18 0x523151ba5386b1a58673b563b372a1526532b1325132a2b85386a8b576b3b563b2636532))).map Grid.toRows)
private def box12112_18_gram245_run0 : Option (Grid 12) := box12112_18_gram245_run0Rows.map Grid.ofRows
private theorem box12112_18_gram245_run0_eq : (box12112_18_gram244_left.bind (run row12112Orientation.signs 18 0x523151ba5386b1a58673b563b372a1526532b1325132a2b85386a8b576b3b563b2636532)) = box12112_18_gram245_run0 := by decide +kernel

private theorem box12112_18_gram245_run : box12112_18_gram244_left.bind (run row12112Orientation.signs 18 0x523151ba5386b1a58673b563b372a1526532b1325132a2b85386a8b576b3b563b2636532) = box12112_18_gram245_run0 :=
  box12112_18_gram245_run0_eq

def box12112_18_gram245 : Tree 12 := .close 18 0x523151ba5386b1a58673b563b372a1526532b1325132a2b85386a8b576b3b563b2636532
private theorem box12112_18_gram245_checked : box12112_18_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram244_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram245_run (by decide +kernel)

private def box12112_18_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram244_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b563b263726386326532))).map Grid.toRows)
private def box12112_18_gram246_run0 : Option (Grid 12) := box12112_18_gram246_run0Rows.map Grid.ofRows
private theorem box12112_18_gram246_run0_eq : (box12112_18_gram244_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b563b263726386326532)) = box12112_18_gram246_run0 := by decide +kernel

private theorem box12112_18_gram246_run : box12112_18_gram244_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b563b263726386326532) = box12112_18_gram246_run0 :=
  box12112_18_gram246_run0_eq

def box12112_18_gram246 : Tree 12 := .close 17 0x21b7b1a5b563b263b372a152653271325132a2b85386a8b5b563b263726386326532
private theorem box12112_18_gram246_checked : box12112_18_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram246_run (by decide +kernel)

def box12112_18_gram244 : Tree 12 := .split 21 0xb873b372b832b263b372b263b372538676b3b263b372b263b372b26372837263b1628632653261322130 3 6 (4846927394696) box12112_18_gram245 box12112_18_gram246
private theorem box12112_18_gram244_checked : box12112_18_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram244_run box12112_18_gram244_left_eq box12112_18_gram244_right_eq box12112_18_gram245_checked box12112_18_gram246_checked

def box12112_18_gram242 : Tree 12 := .split 2 0x76838652 2 3 (36930289253690) box12112_18_gram243 box12112_18_gram244
private theorem box12112_18_gram242_checked : box12112_18_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram242_run box12112_18_gram242_left_eq box12112_18_gram242_right_eq box12112_18_gram243_checked box12112_18_gram244_checked

def box12112_18_gram220 : Tree 12 := .split 4 0x5163516265326132 2 8 (-138304980232202) box12112_18_gram221 box12112_18_gram242
theorem box12112_18_gram220_checked : box12112_18_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram220_run box12112_18_gram220_left_eq box12112_18_gram220_right_eq box12112_18_gram221_checked box12112_18_gram242_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

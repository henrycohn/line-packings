module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_23_gram593_run : box12112_23_gram592_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram592_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram592_left

private def box12112_23_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_left 0 0 3 6 (42514645235178) false).map Grid.toRows)
private def box12112_23_gram593_left : Option (Grid 12) := box12112_23_gram593_leftRows.map Grid.ofRows
private theorem box12112_23_gram593_left_eq : splitChild? row12112Orientation.signs box12112_23_gram592_left 0 0 3 6 (42514645235178) false = box12112_23_gram593_left := by decide +kernel

private def box12112_23_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram592_left 0 0 3 6 (42514645235178) true).map Grid.toRows)
private def box12112_23_gram593_right : Option (Grid 12) := box12112_23_gram593_rightRows.map Grid.ofRows
private theorem box12112_23_gram593_right_eq : splitChild? row12112Orientation.signs box12112_23_gram592_left 0 0 3 6 (42514645235178) true = box12112_23_gram593_right := by decide +kernel

private theorem box12112_23_gram594_run : box12112_23_gram593_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram593_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram593_left

private def box12112_23_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram593_left 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram594_left : Option (Grid 12) := box12112_23_gram594_leftRows.map Grid.ofRows
private theorem box12112_23_gram594_left_eq : splitChild? row12112Orientation.signs box12112_23_gram593_left 0 0 2 8 (-185448702706802) false = box12112_23_gram594_left := by decide +kernel

private def box12112_23_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram593_left 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram594_right : Option (Grid 12) := box12112_23_gram594_rightRows.map Grid.ofRows
private theorem box12112_23_gram594_right_eq : splitChild? row12112Orientation.signs box12112_23_gram593_left 0 0 2 8 (-185448702706802) true = box12112_23_gram594_right := by decide +kernel

private def box12112_23_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram594_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram595_run0 : Option (Grid 12) := box12112_23_gram595_run0Rows.map Grid.ofRows
private theorem box12112_23_gram595_run0_eq : (box12112_23_gram594_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram595_run0 := by decide +kernel

private theorem box12112_23_gram595_run : box12112_23_gram594_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram595_run0 :=
  box12112_23_gram595_run0_eq

def box12112_23_gram595 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram595_checked : box12112_23_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram594_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram595_run (by decide +kernel)

private theorem box12112_23_gram596_run : box12112_23_gram594_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram594_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram594_right

private def box12112_23_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram594_right 0 0 2 3 (46341598655164) false).map Grid.toRows)
private def box12112_23_gram596_left : Option (Grid 12) := box12112_23_gram596_leftRows.map Grid.ofRows
private theorem box12112_23_gram596_left_eq : splitChild? row12112Orientation.signs box12112_23_gram594_right 0 0 2 3 (46341598655164) false = box12112_23_gram596_left := by decide +kernel

private def box12112_23_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram594_right 0 0 2 3 (46341598655164) true).map Grid.toRows)
private def box12112_23_gram596_right : Option (Grid 12) := box12112_23_gram596_rightRows.map Grid.ofRows
private theorem box12112_23_gram596_right_eq : splitChild? row12112Orientation.signs box12112_23_gram594_right 0 0 2 3 (46341598655164) true = box12112_23_gram596_right := by decide +kernel

private theorem box12112_23_gram597_run : box12112_23_gram596_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram596_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram596_left

private def box12112_23_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram596_left 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram597_left : Option (Grid 12) := box12112_23_gram597_leftRows.map Grid.ofRows
private theorem box12112_23_gram597_left_eq : splitChild? row12112Orientation.signs box12112_23_gram596_left 0 0 3 6 (30678468893283) false = box12112_23_gram597_left := by decide +kernel

private def box12112_23_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram596_left 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram597_right : Option (Grid 12) := box12112_23_gram597_rightRows.map Grid.ofRows
private theorem box12112_23_gram597_right_eq : splitChild? row12112Orientation.signs box12112_23_gram596_left 0 0 3 6 (30678468893283) true = box12112_23_gram597_right := by decide +kernel

private def box12112_23_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram597_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_23_gram598_run0 : Option (Grid 12) := box12112_23_gram598_run0Rows.map Grid.ofRows
private theorem box12112_23_gram598_run0_eq : (box12112_23_gram597_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_23_gram598_run0 := by decide +kernel

private theorem box12112_23_gram598_run : box12112_23_gram597_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_23_gram598_run0 :=
  box12112_23_gram598_run0_eq

private def box12112_23_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram598_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram598_left : Option (Grid 12) := box12112_23_gram598_leftRows.map Grid.ofRows
private theorem box12112_23_gram598_left_eq : splitChild? row12112Orientation.signs box12112_23_gram598_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram598_left := by decide +kernel

private def box12112_23_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram598_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram598_right : Option (Grid 12) := box12112_23_gram598_rightRows.map Grid.ofRows
private theorem box12112_23_gram598_right_eq : splitChild? row12112Orientation.signs box12112_23_gram598_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram598_right := by decide +kernel

private def box12112_23_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram598_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram599_run0 : Option (Grid 12) := box12112_23_gram599_run0Rows.map Grid.ofRows
private theorem box12112_23_gram599_run0_eq : (box12112_23_gram598_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram599_run0 := by decide +kernel

private theorem box12112_23_gram599_run : box12112_23_gram598_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram599_run0 :=
  box12112_23_gram599_run0_eq

def box12112_23_gram599 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram599_checked : box12112_23_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram598_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram599_run (by decide +kernel)

private def box12112_23_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram598_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_23_gram600_run0 : Option (Grid 12) := box12112_23_gram600_run0Rows.map Grid.ofRows
private theorem box12112_23_gram600_run0_eq : (box12112_23_gram598_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768350828632)) = box12112_23_gram600_run0 := by decide +kernel

private theorem box12112_23_gram600_run : box12112_23_gram598_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768350828632) = box12112_23_gram600_run0 :=
  box12112_23_gram600_run0_eq

private def box12112_23_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram600_run0 0 0 2 3 (36191711078813) false).map Grid.toRows)
private def box12112_23_gram600_left : Option (Grid 12) := box12112_23_gram600_leftRows.map Grid.ofRows
private theorem box12112_23_gram600_left_eq : splitChild? row12112Orientation.signs box12112_23_gram600_run0 0 0 2 3 (36191711078813) false = box12112_23_gram600_left := by decide +kernel

private def box12112_23_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram600_run0 0 0 2 3 (36191711078813) true).map Grid.toRows)
private def box12112_23_gram600_right : Option (Grid 12) := box12112_23_gram600_rightRows.map Grid.ofRows
private theorem box12112_23_gram600_right_eq : splitChild? row12112Orientation.signs box12112_23_gram600_run0 0 0 2 3 (36191711078813) true = box12112_23_gram600_right := by decide +kernel

private def box12112_23_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram600_left.bind (run row12112Orientation.signs 32 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba958672858673b563b263b37276327532b4324251431054bab563b263b3724051421054ba72857283b5637563b26351635382b3725062863265326132513260322130))).map Grid.toRows)
private def box12112_23_gram601_run0 : Option (Grid 12) := box12112_23_gram601_run0Rows.map Grid.ofRows
private theorem box12112_23_gram601_run0_eq : (box12112_23_gram600_left.bind (run row12112Orientation.signs 32 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba958672858673b563b263b37276327532b4324251431054bab563b263b3724051421054ba72857283b5637563b26351635382b3725062863265326132513260322130)) = box12112_23_gram601_run0 := by decide +kernel

private def box12112_23_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram601_run0.bind (run row12112Orientation.signs 32 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba9586))).map Grid.toRows)
private def box12112_23_gram601_run32 : Option (Grid 12) := box12112_23_gram601_run32Rows.map Grid.ofRows
private theorem box12112_23_gram601_run32_eq : (box12112_23_gram601_run0.bind (run row12112Orientation.signs 32 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba9586)) = box12112_23_gram601_run32 := by decide +kernel

private def box12112_23_gram601_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram601_run32.bind (run row12112Orientation.signs 4 0x8196619491747483))).map Grid.toRows)
private def box12112_23_gram601_run64 : Option (Grid 12) := box12112_23_gram601_run64Rows.map Grid.ofRows
private theorem box12112_23_gram601_run64_eq : (box12112_23_gram601_run32.bind (run row12112Orientation.signs 4 0x8196619491747483)) = box12112_23_gram601_run64 := by decide +kernel

private theorem box12112_23_gram601_run : box12112_23_gram600_left.bind (run row12112Orientation.signs 68 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba958672858673b563b263b37276327532b4324251431054bab563b263b3724051421054ba72857283b5637563b26351635382b3725062863265326132513260322130) = box12112_23_gram601_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba958672858673b563b263b37276327532b4324251431054bab563b263b3724051421054ba72857283b5637563b26351635382b3725062863265326132513260322130 box12112_23_gram601_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba9586 box12112_23_gram601_run32_eq (box12112_23_gram601_run64_eq))

def box12112_23_gram601 : Tree 12 := .close 68 0x819661949174748374b243b29172b432743264324231813043108496429692869265867343b280627632b4326431423140314310b26343b2b372b432713264514251405154ba958672858673b563b263b37276327532b4324251431054bab563b263b3724051421054ba72857283b5637563b26351635382b3725062863265326132513260322130
private theorem box12112_23_gram601_checked : box12112_23_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram601_run (by decide +kernel)

private def box12112_23_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram600_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram602_run0 : Option (Grid 12) := box12112_23_gram602_run0Rows.map Grid.ofRows
private theorem box12112_23_gram602_run0_eq : (box12112_23_gram600_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram602_run0 := by decide +kernel

private theorem box12112_23_gram602_run : box12112_23_gram600_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram602_run0 :=
  box12112_23_gram602_run0_eq

def box12112_23_gram602 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram602_checked : box12112_23_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram600_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram602_run (by decide +kernel)

def box12112_23_gram600 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b37272857563b263768350828632 2 3 (36191711078813) box12112_23_gram601 box12112_23_gram602
private theorem box12112_23_gram600_checked : box12112_23_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram598_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram600_run box12112_23_gram600_left_eq box12112_23_gram600_right_eq box12112_23_gram601_checked box12112_23_gram602_checked

def box12112_23_gram598 : Tree 12 := .split 1 0x6532 2 8 (-174062497049349) box12112_23_gram599 box12112_23_gram600
private theorem box12112_23_gram598_checked : box12112_23_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram597_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram598_run box12112_23_gram598_left_eq box12112_23_gram598_right_eq box12112_23_gram599_checked box12112_23_gram600_checked

private def box12112_23_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram597_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_23_gram603_run0 : Option (Grid 12) := box12112_23_gram603_run0Rows.map Grid.ofRows
private theorem box12112_23_gram603_run0_eq : (box12112_23_gram597_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_23_gram603_run0 := by decide +kernel

private theorem box12112_23_gram603_run : box12112_23_gram597_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_23_gram603_run0 :=
  box12112_23_gram603_run0_eq

private def box12112_23_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram603_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram603_left : Option (Grid 12) := box12112_23_gram603_leftRows.map Grid.ofRows
private theorem box12112_23_gram603_left_eq : splitChild? row12112Orientation.signs box12112_23_gram603_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram603_left := by decide +kernel

private def box12112_23_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram603_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram603_right : Option (Grid 12) := box12112_23_gram603_rightRows.map Grid.ofRows
private theorem box12112_23_gram603_right_eq : splitChild? row12112Orientation.signs box12112_23_gram603_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram603_right := by decide +kernel

private def box12112_23_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram603_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram604_run0 : Option (Grid 12) := box12112_23_gram604_run0Rows.map Grid.ofRows
private theorem box12112_23_gram604_run0_eq : (box12112_23_gram603_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram604_run0 := by decide +kernel

private theorem box12112_23_gram604_run : box12112_23_gram603_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram604_run0 :=
  box12112_23_gram604_run0_eq

def box12112_23_gram604 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram604_checked : box12112_23_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram603_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram604_run (by decide +kernel)

private def box12112_23_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram603_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_23_gram605_run0 : Option (Grid 12) := box12112_23_gram605_run0Rows.map Grid.ofRows
private theorem box12112_23_gram605_run0_eq : (box12112_23_gram603_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632)) = box12112_23_gram605_run0 := by decide +kernel

private theorem box12112_23_gram605_run : box12112_23_gram603_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632) = box12112_23_gram605_run0 :=
  box12112_23_gram605_run0_eq

private def box12112_23_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram605_run0 0 0 2 3 (36191711078813) false).map Grid.toRows)
private def box12112_23_gram605_left : Option (Grid 12) := box12112_23_gram605_leftRows.map Grid.ofRows
private theorem box12112_23_gram605_left_eq : splitChild? row12112Orientation.signs box12112_23_gram605_run0 0 0 2 3 (36191711078813) false = box12112_23_gram605_left := by decide +kernel

private def box12112_23_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram605_run0 0 0 2 3 (36191711078813) true).map Grid.toRows)
private def box12112_23_gram605_right : Option (Grid 12) := box12112_23_gram605_rightRows.map Grid.ofRows
private theorem box12112_23_gram605_right_eq : splitChild? row12112Orientation.signs box12112_23_gram605_run0 0 0 2 3 (36191711078813) true = box12112_23_gram605_right := by decide +kernel

private def box12112_23_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram605_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72857532b43242514051431054ba9265b563b263b37250624051421054ba958672857283b5637563b263516386535382b3726532613251322130))).map Grid.toRows)
private def box12112_23_gram606_run0 : Option (Grid 12) := box12112_23_gram606_run0Rows.map Grid.ofRows
private theorem box12112_23_gram606_run0_eq : (box12112_23_gram605_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72857532b43242514051431054ba9265b563b263b37250624051421054ba958672857283b5637563b263516386535382b3726532613251322130)) = box12112_23_gram606_run0 := by decide +kernel

private def box12112_23_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram606_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b4324251))).map Grid.toRows)
private def box12112_23_gram606_run32 : Option (Grid 12) := box12112_23_gram606_run32Rows.map Grid.ofRows
private theorem box12112_23_gram606_run32_eq : (box12112_23_gram606_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b4324251)) = box12112_23_gram606_run32 := by decide +kernel

private theorem box12112_23_gram606_run : box12112_23_gram605_left.bind (run row12112Orientation.signs 54 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72857532b43242514051431054ba9265b563b263b37250624051421054ba958672857283b5637563b263516386535382b3726532613251322130) = box12112_23_gram606_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72857532b43242514051431054ba9265b563b263b37250624051421054ba958672857283b5637563b263516386535382b3726532613251322130 box12112_23_gram606_run0_eq (box12112_23_gram606_run32_eq)

def box12112_23_gram606 : Tree 12 := .close 54 0xb1a4a154b432b1324231431054ba4296b1a4645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba72857532b43242514051431054ba9265b563b263b37250624051421054ba958672857283b5637563b263516386535382b3726532613251322130
private theorem box12112_23_gram606_checked : box12112_23_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram605_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram606_run (by decide +kernel)

private def box12112_23_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram605_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram607_run0 : Option (Grid 12) := box12112_23_gram607_run0Rows.map Grid.ofRows
private theorem box12112_23_gram607_run0_eq : (box12112_23_gram605_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram607_run0 := by decide +kernel

private theorem box12112_23_gram607_run : box12112_23_gram605_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram607_run0 :=
  box12112_23_gram607_run0_eq

def box12112_23_gram607 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram607_checked : box12112_23_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram605_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram607_run (by decide +kernel)

def box12112_23_gram605 : Tree 12 := .split 12 0xb263b372b263b372b263b37272857563b263768350828632 2 3 (36191711078813) box12112_23_gram606 box12112_23_gram607
private theorem box12112_23_gram605_checked : box12112_23_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram605_run box12112_23_gram605_left_eq box12112_23_gram605_right_eq box12112_23_gram606_checked box12112_23_gram607_checked

def box12112_23_gram603 : Tree 12 := .split 1 0x6532 2 8 (-174062497049349) box12112_23_gram604 box12112_23_gram605
private theorem box12112_23_gram603_checked : box12112_23_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram597_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram603_run box12112_23_gram603_left_eq box12112_23_gram603_right_eq box12112_23_gram604_checked box12112_23_gram605_checked

def box12112_23_gram597 : Tree 12 := .split 0 0x0 3 6 (30678468893283) box12112_23_gram598 box12112_23_gram603
private theorem box12112_23_gram597_checked : box12112_23_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram597_run box12112_23_gram597_left_eq box12112_23_gram597_right_eq box12112_23_gram598_checked box12112_23_gram603_checked

private def box12112_23_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram596_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram608_run0 : Option (Grid 12) := box12112_23_gram608_run0Rows.map Grid.ofRows
private theorem box12112_23_gram608_run0_eq : (box12112_23_gram596_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram608_run0 := by decide +kernel

private theorem box12112_23_gram608_run : box12112_23_gram596_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram608_run0 :=
  box12112_23_gram608_run0_eq

def box12112_23_gram608 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram608_checked : box12112_23_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram596_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram608_run (by decide +kernel)

def box12112_23_gram596 : Tree 12 := .split 0 0x0 2 3 (46341598655164) box12112_23_gram597 box12112_23_gram608
private theorem box12112_23_gram596_checked : box12112_23_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram594_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram596_run box12112_23_gram596_left_eq box12112_23_gram596_right_eq box12112_23_gram597_checked box12112_23_gram608_checked

def box12112_23_gram594 : Tree 12 := .split 0 0x0 2 8 (-185448702706802) box12112_23_gram595 box12112_23_gram596
private theorem box12112_23_gram594_checked : box12112_23_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram594_run box12112_23_gram594_left_eq box12112_23_gram594_right_eq box12112_23_gram595_checked box12112_23_gram596_checked

private theorem box12112_23_gram609_run : box12112_23_gram593_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram593_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram593_right

private def box12112_23_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram593_right 0 0 2 8 (-185448702706802) false).map Grid.toRows)
private def box12112_23_gram609_left : Option (Grid 12) := box12112_23_gram609_leftRows.map Grid.ofRows
private theorem box12112_23_gram609_left_eq : splitChild? row12112Orientation.signs box12112_23_gram593_right 0 0 2 8 (-185448702706802) false = box12112_23_gram609_left := by decide +kernel

private def box12112_23_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram593_right 0 0 2 8 (-185448702706802) true).map Grid.toRows)
private def box12112_23_gram609_right : Option (Grid 12) := box12112_23_gram609_rightRows.map Grid.ofRows
private theorem box12112_23_gram609_right_eq : splitChild? row12112Orientation.signs box12112_23_gram593_right 0 0 2 8 (-185448702706802) true = box12112_23_gram609_right := by decide +kernel

private def box12112_23_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram609_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram610_run0 : Option (Grid 12) := box12112_23_gram610_run0Rows.map Grid.ofRows
private theorem box12112_23_gram610_run0_eq : (box12112_23_gram609_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram610_run0 := by decide +kernel

private theorem box12112_23_gram610_run : box12112_23_gram609_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram610_run0 :=
  box12112_23_gram610_run0_eq

def box12112_23_gram610 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram610_checked : box12112_23_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram610_run (by decide +kernel)

private theorem box12112_23_gram611_run : box12112_23_gram609_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram609_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram609_right

private def box12112_23_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram609_right 0 0 2 3 (45311468547546) false).map Grid.toRows)
private def box12112_23_gram611_left : Option (Grid 12) := box12112_23_gram611_leftRows.map Grid.ofRows
private theorem box12112_23_gram611_left_eq : splitChild? row12112Orientation.signs box12112_23_gram609_right 0 0 2 3 (45311468547546) false = box12112_23_gram611_left := by decide +kernel

private def box12112_23_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram609_right 0 0 2 3 (45311468547546) true).map Grid.toRows)
private def box12112_23_gram611_right : Option (Grid 12) := box12112_23_gram611_rightRows.map Grid.ofRows
private theorem box12112_23_gram611_right_eq : splitChild? row12112Orientation.signs box12112_23_gram609_right 0 0 2 3 (45311468547546) true = box12112_23_gram611_right := by decide +kernel

private def box12112_23_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram611_left.bind (run row12112Orientation.signs 6 0x7283b1735162653261322130))).map Grid.toRows)
private def box12112_23_gram612_run0 : Option (Grid 12) := box12112_23_gram612_run0Rows.map Grid.ofRows
private theorem box12112_23_gram612_run0_eq : (box12112_23_gram611_left.bind (run row12112Orientation.signs 6 0x7283b1735162653261322130)) = box12112_23_gram612_run0 := by decide +kernel

private theorem box12112_23_gram612_run : box12112_23_gram611_left.bind (run row12112Orientation.signs 6 0x7283b1735162653261322130) = box12112_23_gram612_run0 :=
  box12112_23_gram612_run0_eq

private def box12112_23_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram612_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram612_left : Option (Grid 12) := box12112_23_gram612_leftRows.map Grid.ofRows
private theorem box12112_23_gram612_left_eq : splitChild? row12112Orientation.signs box12112_23_gram612_run0 0 0 3 6 (54350821577073) false = box12112_23_gram612_left := by decide +kernel

private def box12112_23_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram612_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram612_right : Option (Grid 12) := box12112_23_gram612_rightRows.map Grid.ofRows
private theorem box12112_23_gram612_right_eq : splitChild? row12112Orientation.signs box12112_23_gram612_run0 0 0 3 6 (54350821577073) true = box12112_23_gram612_right := by decide +kernel

private def box12112_23_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram612_left.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_23_gram613_run0 : Option (Grid 12) := box12112_23_gram613_run0Rows.map Grid.ofRows
private theorem box12112_23_gram613_run0_eq : (box12112_23_gram612_left.bind (run row12112Orientation.signs 1 0x5163)) = box12112_23_gram613_run0 := by decide +kernel

private theorem box12112_23_gram613_run : box12112_23_gram612_left.bind (run row12112Orientation.signs 1 0x5163) = box12112_23_gram613_run0 :=
  box12112_23_gram613_run0_eq

private def box12112_23_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram613_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram613_left : Option (Grid 12) := box12112_23_gram613_leftRows.map Grid.ofRows
private theorem box12112_23_gram613_left_eq : splitChild? row12112Orientation.signs box12112_23_gram613_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram613_left := by decide +kernel

private def box12112_23_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram613_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram613_right : Option (Grid 12) := box12112_23_gram613_rightRows.map Grid.ofRows
private theorem box12112_23_gram613_right_eq : splitChild? row12112Orientation.signs box12112_23_gram613_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram613_right := by decide +kernel

private def box12112_23_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram613_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram614_run0 : Option (Grid 12) := box12112_23_gram614_run0Rows.map Grid.ofRows
private theorem box12112_23_gram614_run0_eq : (box12112_23_gram613_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram614_run0 := by decide +kernel

private theorem box12112_23_gram614_run : box12112_23_gram613_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram614_run0 :=
  box12112_23_gram614_run0_eq

def box12112_23_gram614 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram614_checked : box12112_23_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram613_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram614_run (by decide +kernel)

private def box12112_23_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram613_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_23_gram615_run0 : Option (Grid 12) := box12112_23_gram615_run0Rows.map Grid.ofRows
private theorem box12112_23_gram615_run0_eq : (box12112_23_gram613_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768350828632)) = box12112_23_gram615_run0 := by decide +kernel

private theorem box12112_23_gram615_run : box12112_23_gram613_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768350828632) = box12112_23_gram615_run0 :=
  box12112_23_gram615_run0_eq

private def box12112_23_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram615_run0 0 0 2 3 (35676646025004) false).map Grid.toRows)
private def box12112_23_gram615_left : Option (Grid 12) := box12112_23_gram615_leftRows.map Grid.ofRows
private theorem box12112_23_gram615_left_eq : splitChild? row12112Orientation.signs box12112_23_gram615_run0 0 0 2 3 (35676646025004) false = box12112_23_gram615_left := by decide +kernel

private def box12112_23_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram615_run0 0 0 2 3 (35676646025004) true).map Grid.toRows)
private def box12112_23_gram615_right : Option (Grid 12) := box12112_23_gram615_rightRows.map Grid.ofRows
private theorem box12112_23_gram615_right_eq : splitChild? row12112Orientation.signs box12112_23_gram615_run0 0 0 2 3 (35676646025004) true = box12112_23_gram615_right := by decide +kernel

private def box12112_23_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram615_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051431054bab372b43242514051431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b263516350635382b372863265326132513260322130))).map Grid.toRows)
private def box12112_23_gram616_run0 : Option (Grid 12) := box12112_23_gram616_run0Rows.map Grid.ofRows
private theorem box12112_23_gram616_run0_eq : (box12112_23_gram615_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051431054bab372b43242514051431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b263516350635382b372863265326132513260322130)) = box12112_23_gram616_run0 := by decide +kernel

private def box12112_23_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram616_run0.bind (run row12112Orientation.signs 27 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051))).map Grid.toRows)
private def box12112_23_gram616_run32 : Option (Grid 12) := box12112_23_gram616_run32Rows.map Grid.ofRows
private theorem box12112_23_gram616_run32_eq : (box12112_23_gram616_run0.bind (run row12112Orientation.signs 27 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051)) = box12112_23_gram616_run32 := by decide +kernel

private theorem box12112_23_gram616_run : box12112_23_gram615_left.bind (run row12112Orientation.signs 59 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051431054bab372b43242514051431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b263516350635382b372863265326132513260322130) = box12112_23_gram616_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051431054bab372b43242514051431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b263516350635382b372863265326132513260322130 box12112_23_gram616_run0_eq (box12112_23_gram616_run32_eq)

def box12112_23_gram616 : Tree 12 := .close 59 0x541054ba51bab1a4a154b563b372b432b13242314031431054ba4296928672858673b5637563b26376b243b27632b432645142514051431054bab372b43242514051431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b263516350635382b372863265326132513260322130
private theorem box12112_23_gram616_checked : box12112_23_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram615_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram616_run (by decide +kernel)

private def box12112_23_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram615_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram617_run0 : Option (Grid 12) := box12112_23_gram617_run0Rows.map Grid.ofRows
private theorem box12112_23_gram617_run0_eq : (box12112_23_gram615_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram617_run0 := by decide +kernel

private theorem box12112_23_gram617_run : box12112_23_gram615_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram617_run0 :=
  box12112_23_gram617_run0_eq

def box12112_23_gram617 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram617_checked : box12112_23_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram617_run (by decide +kernel)

def box12112_23_gram615 : Tree 12 := .split 8 0xb263b37272857563b263768350828632 2 3 (35676646025004) box12112_23_gram616 box12112_23_gram617
private theorem box12112_23_gram615_checked : box12112_23_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram613_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram615_run box12112_23_gram615_left_eq box12112_23_gram615_right_eq box12112_23_gram616_checked box12112_23_gram617_checked

def box12112_23_gram613 : Tree 12 := .split 1 0x5163 2 8 (-174062497049349) box12112_23_gram614 box12112_23_gram615
private theorem box12112_23_gram613_checked : box12112_23_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram612_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram613_run box12112_23_gram613_left_eq box12112_23_gram613_right_eq box12112_23_gram614_checked box12112_23_gram615_checked

private def box12112_23_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram612_right.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_23_gram618_run0 : Option (Grid 12) := box12112_23_gram618_run0Rows.map Grid.ofRows
private theorem box12112_23_gram618_run0_eq : (box12112_23_gram612_right.bind (run row12112Orientation.signs 1 0x5163)) = box12112_23_gram618_run0 := by decide +kernel

private theorem box12112_23_gram618_run : box12112_23_gram612_right.bind (run row12112Orientation.signs 1 0x5163) = box12112_23_gram618_run0 :=
  box12112_23_gram618_run0_eq

private def box12112_23_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram618_run0 0 0 2 8 (-174062497049349) false).map Grid.toRows)
private def box12112_23_gram618_left : Option (Grid 12) := box12112_23_gram618_leftRows.map Grid.ofRows
private theorem box12112_23_gram618_left_eq : splitChild? row12112Orientation.signs box12112_23_gram618_run0 0 0 2 8 (-174062497049349) false = box12112_23_gram618_left := by decide +kernel

private def box12112_23_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram618_run0 0 0 2 8 (-174062497049349) true).map Grid.toRows)
private def box12112_23_gram618_right : Option (Grid 12) := box12112_23_gram618_rightRows.map Grid.ofRows
private theorem box12112_23_gram618_right_eq : splitChild? row12112Orientation.signs box12112_23_gram618_run0 0 0 2 8 (-174062497049349) true = box12112_23_gram618_right := by decide +kernel

private def box12112_23_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram618_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_23_gram619_run0 : Option (Grid 12) := box12112_23_gram619_run0Rows.map Grid.ofRows
private theorem box12112_23_gram619_run0_eq : (box12112_23_gram618_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_23_gram619_run0 := by decide +kernel

private theorem box12112_23_gram619_run : box12112_23_gram618_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_23_gram619_run0 :=
  box12112_23_gram619_run0_eq

def box12112_23_gram619 : Tree 12 := .close 1 0x8120
private theorem box12112_23_gram619_checked : box12112_23_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram619_run (by decide +kernel)

private def box12112_23_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram618_right.bind (run row12112Orientation.signs 16 0xa8b57285b5637563b26376b2b372b832b263b372b263b37272857563b2637632))).map Grid.toRows)
private def box12112_23_gram620_run0 : Option (Grid 12) := box12112_23_gram620_run0Rows.map Grid.ofRows
private theorem box12112_23_gram620_run0_eq : (box12112_23_gram618_right.bind (run row12112Orientation.signs 16 0xa8b57285b5637563b26376b2b372b832b263b372b263b37272857563b2637632)) = box12112_23_gram620_run0 := by decide +kernel

private theorem box12112_23_gram620_run : box12112_23_gram618_right.bind (run row12112Orientation.signs 16 0xa8b57285b5637563b26376b2b372b832b263b372b263b37272857563b2637632) = box12112_23_gram620_run0 :=
  box12112_23_gram620_run0_eq

private def box12112_23_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram620_run0 0 0 2 3 (35676646025004) false).map Grid.toRows)
private def box12112_23_gram620_left : Option (Grid 12) := box12112_23_gram620_leftRows.map Grid.ofRows
private theorem box12112_23_gram620_left_eq : splitChild? row12112Orientation.signs box12112_23_gram620_run0 0 0 2 3 (35676646025004) false = box12112_23_gram620_left := by decide +kernel

private def box12112_23_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram620_run0 0 0 2 3 (35676646025004) true).map Grid.toRows)
private def box12112_23_gram620_right : Option (Grid 12) := box12112_23_gram620_rightRows.map Grid.ofRows
private theorem box12112_23_gram620_right_eq : splitChild? row12112Orientation.signs box12112_23_gram620_run0 0 0 2 3 (35676646025004) true = box12112_23_gram620_right := by decide +kernel

private def box12112_23_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram620_left.bind (run row12112Orientation.signs 32 0x325151bab563b372b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1526532a2b8a3b6a8b5a28572857283b873b5637563b263a6b276b25382b372b362653251322130))).map Grid.toRows)
private def box12112_23_gram621_run0 : Option (Grid 12) := box12112_23_gram621_run0Rows.map Grid.ofRows
private theorem box12112_23_gram621_run0_eq : (box12112_23_gram620_left.bind (run row12112Orientation.signs 32 0x325151bab563b372b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1526532a2b8a3b6a8b5a28572857283b873b5637563b263a6b276b25382b372b362653251322130)) = box12112_23_gram621_run0 := by decide +kernel

private def box12112_23_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram621_run0.bind (run row12112Orientation.signs 8 0x325151bab563b372b132a132a3b8a2b8))).map Grid.toRows)
private def box12112_23_gram621_run32 : Option (Grid 12) := box12112_23_gram621_run32Rows.map Grid.ofRows
private theorem box12112_23_gram621_run32_eq : (box12112_23_gram621_run0.bind (run row12112Orientation.signs 8 0x325151bab563b372b132a132a3b8a2b8)) = box12112_23_gram621_run32 := by decide +kernel

private theorem box12112_23_gram621_run : box12112_23_gram620_left.bind (run row12112Orientation.signs 40 0x325151bab563b372b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1526532a2b8a3b6a8b5a28572857283b873b5637563b263a6b276b25382b372b362653251322130) = box12112_23_gram621_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x325151bab563b372b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1526532a2b8a3b6a8b5a28572857283b873b5637563b263a6b276b25382b372b362653251322130 box12112_23_gram621_run0_eq (box12112_23_gram621_run32_eq)

def box12112_23_gram621 : Tree 12 := .close 40 0x325151bab563b372b132a132a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1526532a2b8a3b6a8b5a28572857283b873b5637563b263a6b276b25382b372b362653251322130
private theorem box12112_23_gram621_checked : box12112_23_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram620_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram621_run (by decide +kernel)

private def box12112_23_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram620_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram622_run0 : Option (Grid 12) := box12112_23_gram622_run0Rows.map Grid.ofRows
private theorem box12112_23_gram622_run0_eq : (box12112_23_gram620_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram622_run0 := by decide +kernel

private theorem box12112_23_gram622_run : box12112_23_gram620_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram622_run0 :=
  box12112_23_gram622_run0_eq

def box12112_23_gram622 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram622_checked : box12112_23_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram620_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram622_run (by decide +kernel)

def box12112_23_gram620 : Tree 12 := .split 16 0xa8b57285b5637563b26376b2b372b832b263b372b263b37272857563b2637632 2 3 (35676646025004) box12112_23_gram621 box12112_23_gram622
private theorem box12112_23_gram620_checked : box12112_23_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram618_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram620_run box12112_23_gram620_left_eq box12112_23_gram620_right_eq box12112_23_gram621_checked box12112_23_gram622_checked

def box12112_23_gram618 : Tree 12 := .split 1 0x5163 2 8 (-174062497049349) box12112_23_gram619 box12112_23_gram620
private theorem box12112_23_gram618_checked : box12112_23_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram612_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram618_run box12112_23_gram618_left_eq box12112_23_gram618_right_eq box12112_23_gram619_checked box12112_23_gram620_checked

def box12112_23_gram612 : Tree 12 := .split 6 0x7283b1735162653261322130 3 6 (54350821577073) box12112_23_gram613 box12112_23_gram618
private theorem box12112_23_gram612_checked : box12112_23_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram611_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram612_run box12112_23_gram612_left_eq box12112_23_gram612_right_eq box12112_23_gram613_checked box12112_23_gram618_checked

private def box12112_23_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram611_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram623_run0 : Option (Grid 12) := box12112_23_gram623_run0Rows.map Grid.ofRows
private theorem box12112_23_gram623_run0_eq : (box12112_23_gram611_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram623_run0 := by decide +kernel

private theorem box12112_23_gram623_run : box12112_23_gram611_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram623_run0 :=
  box12112_23_gram623_run0_eq

def box12112_23_gram623 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram623_checked : box12112_23_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram623_run (by decide +kernel)

def box12112_23_gram611 : Tree 12 := .split 0 0x0 2 3 (45311468547546) box12112_23_gram612 box12112_23_gram623
private theorem box12112_23_gram611_checked : box12112_23_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram609_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram611_run box12112_23_gram611_left_eq box12112_23_gram611_right_eq box12112_23_gram612_checked box12112_23_gram623_checked

def box12112_23_gram609 : Tree 12 := .split 0 0x0 2 8 (-185448702706802) box12112_23_gram610 box12112_23_gram611
private theorem box12112_23_gram609_checked : box12112_23_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram609_run box12112_23_gram609_left_eq box12112_23_gram609_right_eq box12112_23_gram610_checked box12112_23_gram611_checked

def box12112_23_gram593 : Tree 12 := .split 0 0x0 3 6 (42514645235178) box12112_23_gram594 box12112_23_gram609
theorem box12112_23_gram593_checked : box12112_23_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram592_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram593_run box12112_23_gram593_left_eq box12112_23_gram593_right_eq box12112_23_gram594_checked box12112_23_gram609_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

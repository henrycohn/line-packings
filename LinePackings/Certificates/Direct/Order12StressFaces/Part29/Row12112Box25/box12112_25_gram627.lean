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
private theorem box12112_25_gram627_run : box12112_25_gram626_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram626_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram626_left

private def box12112_25_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_left 0 0 3 6 (43297677224781) false).map Grid.toRows)
private def box12112_25_gram627_left : Option (Grid 12) := box12112_25_gram627_leftRows.map Grid.ofRows
private theorem box12112_25_gram627_left_eq : splitChild? row12112Orientation.signs box12112_25_gram626_left 0 0 3 6 (43297677224781) false = box12112_25_gram627_left := by decide +kernel

private def box12112_25_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram626_left 0 0 3 6 (43297677224781) true).map Grid.toRows)
private def box12112_25_gram627_right : Option (Grid 12) := box12112_25_gram627_rightRows.map Grid.ofRows
private theorem box12112_25_gram627_right_eq : splitChild? row12112Orientation.signs box12112_25_gram626_left 0 0 3 6 (43297677224781) true = box12112_25_gram627_right := by decide +kernel

private theorem box12112_25_gram628_run : box12112_25_gram627_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram627_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram627_left

private def box12112_25_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram627_left 0 0 2 8 (-185908604231445) false).map Grid.toRows)
private def box12112_25_gram628_left : Option (Grid 12) := box12112_25_gram628_leftRows.map Grid.ofRows
private theorem box12112_25_gram628_left_eq : splitChild? row12112Orientation.signs box12112_25_gram627_left 0 0 2 8 (-185908604231445) false = box12112_25_gram628_left := by decide +kernel

private def box12112_25_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram627_left 0 0 2 8 (-185908604231445) true).map Grid.toRows)
private def box12112_25_gram628_right : Option (Grid 12) := box12112_25_gram628_rightRows.map Grid.ofRows
private theorem box12112_25_gram628_right_eq : splitChild? row12112Orientation.signs box12112_25_gram627_left 0 0 2 8 (-185908604231445) true = box12112_25_gram628_right := by decide +kernel

private def box12112_25_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram628_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram629_run0 : Option (Grid 12) := box12112_25_gram629_run0Rows.map Grid.ofRows
private theorem box12112_25_gram629_run0_eq : (box12112_25_gram628_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram629_run0 := by decide +kernel

private theorem box12112_25_gram629_run : box12112_25_gram628_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram629_run0 :=
  box12112_25_gram629_run0_eq

def box12112_25_gram629 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram629_checked : box12112_25_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram628_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram629_run (by decide +kernel)

private theorem box12112_25_gram630_run : box12112_25_gram628_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram628_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram628_right

private def box12112_25_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram628_right 0 0 2 3 (43113619790621) false).map Grid.toRows)
private def box12112_25_gram630_left : Option (Grid 12) := box12112_25_gram630_leftRows.map Grid.ofRows
private theorem box12112_25_gram630_left_eq : splitChild? row12112Orientation.signs box12112_25_gram628_right 0 0 2 3 (43113619790621) false = box12112_25_gram630_left := by decide +kernel

private def box12112_25_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram628_right 0 0 2 3 (43113619790621) true).map Grid.toRows)
private def box12112_25_gram630_right : Option (Grid 12) := box12112_25_gram630_rightRows.map Grid.ofRows
private theorem box12112_25_gram630_right_eq : splitChild? row12112Orientation.signs box12112_25_gram628_right 0 0 2 3 (43113619790621) true = box12112_25_gram630_right := by decide +kernel

private theorem box12112_25_gram631_run : box12112_25_gram630_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram630_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram630_left

private def box12112_25_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram630_left 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram631_left : Option (Grid 12) := box12112_25_gram631_leftRows.map Grid.ofRows
private theorem box12112_25_gram631_left_eq : splitChild? row12112Orientation.signs box12112_25_gram630_left 0 0 3 6 (31491043460220) false = box12112_25_gram631_left := by decide +kernel

private def box12112_25_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram630_left 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram631_right : Option (Grid 12) := box12112_25_gram631_rightRows.map Grid.ofRows
private theorem box12112_25_gram631_right_eq : splitChild? row12112Orientation.signs box12112_25_gram630_left 0 0 3 6 (31491043460220) true = box12112_25_gram631_right := by decide +kernel

private def box12112_25_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram631_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_25_gram632_run0 : Option (Grid 12) := box12112_25_gram632_run0Rows.map Grid.ofRows
private theorem box12112_25_gram632_run0_eq : (box12112_25_gram631_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_25_gram632_run0 := by decide +kernel

private theorem box12112_25_gram632_run : box12112_25_gram631_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_25_gram632_run0 :=
  box12112_25_gram632_run0_eq

private def box12112_25_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram632_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram632_left : Option (Grid 12) := box12112_25_gram632_leftRows.map Grid.ofRows
private theorem box12112_25_gram632_left_eq : splitChild? row12112Orientation.signs box12112_25_gram632_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram632_left := by decide +kernel

private def box12112_25_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram632_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram632_right : Option (Grid 12) := box12112_25_gram632_rightRows.map Grid.ofRows
private theorem box12112_25_gram632_right_eq : splitChild? row12112Orientation.signs box12112_25_gram632_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram632_right := by decide +kernel

private def box12112_25_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram632_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram633_run0 : Option (Grid 12) := box12112_25_gram633_run0Rows.map Grid.ofRows
private theorem box12112_25_gram633_run0_eq : (box12112_25_gram632_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram633_run0 := by decide +kernel

private theorem box12112_25_gram633_run : box12112_25_gram632_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram633_run0 :=
  box12112_25_gram633_run0_eq

def box12112_25_gram633 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram633_checked : box12112_25_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram632_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram633_run (by decide +kernel)

private def box12112_25_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram632_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_25_gram634_run0 : Option (Grid 12) := box12112_25_gram634_run0Rows.map Grid.ofRows
private theorem box12112_25_gram634_run0_eq : (box12112_25_gram632_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263768350828632)) = box12112_25_gram634_run0 := by decide +kernel

private theorem box12112_25_gram634_run : box12112_25_gram632_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563b263768350828632) = box12112_25_gram634_run0 :=
  box12112_25_gram634_run0_eq

private def box12112_25_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram634_run0 0 0 2 3 (35124302070849) false).map Grid.toRows)
private def box12112_25_gram634_left : Option (Grid 12) := box12112_25_gram634_leftRows.map Grid.ofRows
private theorem box12112_25_gram634_left_eq : splitChild? row12112Orientation.signs box12112_25_gram634_run0 0 0 2 3 (35124302070849) false = box12112_25_gram634_left := by decide +kernel

private def box12112_25_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram634_run0 0 0 2 3 (35124302070849) true).map Grid.toRows)
private def box12112_25_gram634_right : Option (Grid 12) := box12112_25_gram634_rightRows.map Grid.ofRows
private theorem box12112_25_gram634_right_eq : splitChild? row12112Orientation.signs box12112_25_gram634_run0 0 0 2 3 (35124302070849) true = box12112_25_gram634_right := by decide +kernel

private def box12112_25_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram634_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743274314231431043b2b372917264514251405154bab43271324251431054ba92868673b563b263b372506276324051421054ba7283b563b26351635382b37265328132613251322130))).map Grid.toRows)
private def box12112_25_gram635_run0 : Option (Grid 12) := box12112_25_gram635_run0Rows.map Grid.ofRows
private theorem box12112_25_gram635_run0_eq : (box12112_25_gram634_left.bind (run row12112Orientation.signs 32 0x81966194917474b2b432743274314231431043b2b372917264514251405154bab43271324251431054ba92868673b563b263b372506276324051421054ba7283b563b26351635382b37265328132613251322130)) = box12112_25_gram635_run0 := by decide +kernel

private def box12112_25_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram635_run0.bind (run row12112Orientation.signs 10 0x81966194917474b2b432743274314231431043b2))).map Grid.toRows)
private def box12112_25_gram635_run32 : Option (Grid 12) := box12112_25_gram635_run32Rows.map Grid.ofRows
private theorem box12112_25_gram635_run32_eq : (box12112_25_gram635_run0.bind (run row12112Orientation.signs 10 0x81966194917474b2b432743274314231431043b2)) = box12112_25_gram635_run32 := by decide +kernel

private theorem box12112_25_gram635_run : box12112_25_gram634_left.bind (run row12112Orientation.signs 42 0x81966194917474b2b432743274314231431043b2b372917264514251405154bab43271324251431054ba92868673b563b263b372506276324051421054ba7283b563b26351635382b37265328132613251322130) = box12112_25_gram635_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x81966194917474b2b432743274314231431043b2b372917264514251405154bab43271324251431054ba92868673b563b263b372506276324051421054ba7283b563b26351635382b37265328132613251322130 box12112_25_gram635_run0_eq (box12112_25_gram635_run32_eq)

def box12112_25_gram635 : Tree 12 := .close 42 0x81966194917474b2b432743274314231431043b2b372917264514251405154bab43271324251431054ba92868673b563b263b372506276324051421054ba7283b563b26351635382b37265328132613251322130
private theorem box12112_25_gram635_checked : box12112_25_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram635_run (by decide +kernel)

private def box12112_25_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram634_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram636_run0 : Option (Grid 12) := box12112_25_gram636_run0Rows.map Grid.ofRows
private theorem box12112_25_gram636_run0_eq : (box12112_25_gram634_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram636_run0 := by decide +kernel

private theorem box12112_25_gram636_run : box12112_25_gram634_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram636_run0 :=
  box12112_25_gram636_run0_eq

def box12112_25_gram636 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram636_checked : box12112_25_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram636_run (by decide +kernel)

def box12112_25_gram634 : Tree 12 := .split 10 0xb263b372b263b37272857563b263768350828632 2 3 (35124302070849) box12112_25_gram635 box12112_25_gram636
private theorem box12112_25_gram634_checked : box12112_25_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram632_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram634_run box12112_25_gram634_left_eq box12112_25_gram634_right_eq box12112_25_gram635_checked box12112_25_gram636_checked

def box12112_25_gram632 : Tree 12 := .split 1 0x6532 2 8 (-174567631382848) box12112_25_gram633 box12112_25_gram634
private theorem box12112_25_gram632_checked : box12112_25_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram631_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram632_run box12112_25_gram632_left_eq box12112_25_gram632_right_eq box12112_25_gram633_checked box12112_25_gram634_checked

private def box12112_25_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram631_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_25_gram637_run0 : Option (Grid 12) := box12112_25_gram637_run0Rows.map Grid.ofRows
private theorem box12112_25_gram637_run0_eq : (box12112_25_gram631_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_25_gram637_run0 := by decide +kernel

private theorem box12112_25_gram637_run : box12112_25_gram631_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_25_gram637_run0 :=
  box12112_25_gram637_run0_eq

private def box12112_25_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram637_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram637_left : Option (Grid 12) := box12112_25_gram637_leftRows.map Grid.ofRows
private theorem box12112_25_gram637_left_eq : splitChild? row12112Orientation.signs box12112_25_gram637_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram637_left := by decide +kernel

private def box12112_25_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram637_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram637_right : Option (Grid 12) := box12112_25_gram637_rightRows.map Grid.ofRows
private theorem box12112_25_gram637_right_eq : splitChild? row12112Orientation.signs box12112_25_gram637_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram637_right := by decide +kernel

private def box12112_25_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram637_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram638_run0 : Option (Grid 12) := box12112_25_gram638_run0Rows.map Grid.ofRows
private theorem box12112_25_gram638_run0_eq : (box12112_25_gram637_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram638_run0 := by decide +kernel

private theorem box12112_25_gram638_run : box12112_25_gram637_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram638_run0 :=
  box12112_25_gram638_run0_eq

def box12112_25_gram638 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram638_checked : box12112_25_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram638_run (by decide +kernel)

private def box12112_25_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram637_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728575637683b26350828632))).map Grid.toRows)
private def box12112_25_gram639_run0 : Option (Grid 12) := box12112_25_gram639_run0Rows.map Grid.ofRows
private theorem box12112_25_gram639_run0_eq : (box12112_25_gram637_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728575637683b26350828632)) = box12112_25_gram639_run0 := by decide +kernel

private theorem box12112_25_gram639_run : box12112_25_gram637_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372728575637683b26350828632) = box12112_25_gram639_run0 :=
  box12112_25_gram639_run0_eq

private def box12112_25_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram639_run0 0 0 2 3 (35124302070849) false).map Grid.toRows)
private def box12112_25_gram639_left : Option (Grid 12) := box12112_25_gram639_leftRows.map Grid.ofRows
private theorem box12112_25_gram639_left_eq : splitChild? row12112Orientation.signs box12112_25_gram639_run0 0 0 2 3 (35124302070849) false = box12112_25_gram639_left := by decide +kernel

private def box12112_25_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram639_run0 0 0 2 3 (35124302070849) true).map Grid.toRows)
private def box12112_25_gram639_right : Option (Grid 12) := box12112_25_gram639_rightRows.map Grid.ofRows
private theorem box12112_25_gram639_right_eq : splitChild? row12112Orientation.signs box12112_25_gram639_run0 0 0 2 3 (35124302070849) true = box12112_25_gram639_right := by decide +kernel

private def box12112_25_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram639_left.bind (run row12112Orientation.signs 32 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba928672859265b563b263b3725062753265324051421054ba9586728572838673b5637563b26351635382b3728062506286327632653281326132513260322130))).map Grid.toRows)
private def box12112_25_gram640_run0 : Option (Grid 12) := box12112_25_gram640_run0Rows.map Grid.ofRows
private theorem box12112_25_gram640_run0_eq : (box12112_25_gram639_left.bind (run row12112Orientation.signs 32 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba928672859265b563b263b3725062753265324051421054ba9586728572838673b5637563b26351635382b3728062506286327632653281326132513260322130)) = box12112_25_gram640_run0 := by decide +kernel

private def box12112_25_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram640_run0.bind (run row12112Orientation.signs 32 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba))).map Grid.toRows)
private def box12112_25_gram640_run32 : Option (Grid 12) := box12112_25_gram640_run32Rows.map Grid.ofRows
private theorem box12112_25_gram640_run32_eq : (box12112_25_gram640_run0.bind (run row12112Orientation.signs 32 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba)) = box12112_25_gram640_run32 := by decide +kernel

private def box12112_25_gram640_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram640_run32.bind (run row12112Orientation.signs 10 0x819661949174814374b243b2b3729172b4327432))).map Grid.toRows)
private def box12112_25_gram640_run64 : Option (Grid 12) := box12112_25_gram640_run64Rows.map Grid.ofRows
private theorem box12112_25_gram640_run64_eq : (box12112_25_gram640_run32.bind (run row12112Orientation.signs 10 0x819661949174814374b243b2b3729172b4327432)) = box12112_25_gram640_run64 := by decide +kernel

private theorem box12112_25_gram640_run : box12112_25_gram639_left.bind (run row12112Orientation.signs 74 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba928672859265b563b263b3725062753265324051421054ba9586728572838673b5637563b26351635382b3728062506286327632653281326132513260322130) = box12112_25_gram640_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba928672859265b563b263b3725062753265324051421054ba9586728572838673b5637563b26351635382b3728062506286327632653281326132513260322130 box12112_25_gram640_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba box12112_25_gram640_run32_eq (box12112_25_gram640_run64_eq))

def box12112_25_gram640 : Tree 12 := .close 74 0x819661949174814374b243b2b3729172b43274327132423184908450431054ba84964296b26374b243b2b372b43264514251405154ba92869086728590658673b563b263b372906276327532b4324251431054ba928672859265b563b263b3725062753265324051421054ba9586728572838673b5637563b26351635382b3728062506286327632653281326132513260322130
private theorem box12112_25_gram640_checked : box12112_25_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram639_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram640_run (by decide +kernel)

private def box12112_25_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram639_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram641_run0 : Option (Grid 12) := box12112_25_gram641_run0Rows.map Grid.ofRows
private theorem box12112_25_gram641_run0_eq : (box12112_25_gram639_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram641_run0 := by decide +kernel

private theorem box12112_25_gram641_run : box12112_25_gram639_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram641_run0 :=
  box12112_25_gram641_run0_eq

def box12112_25_gram641 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram641_checked : box12112_25_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram639_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram641_run (by decide +kernel)

def box12112_25_gram639 : Tree 12 := .split 10 0xb263b372b263b372728575637683b26350828632 2 3 (35124302070849) box12112_25_gram640 box12112_25_gram641
private theorem box12112_25_gram639_checked : box12112_25_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram637_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram639_run box12112_25_gram639_left_eq box12112_25_gram639_right_eq box12112_25_gram640_checked box12112_25_gram641_checked

def box12112_25_gram637 : Tree 12 := .split 1 0x6532 2 8 (-174567631382848) box12112_25_gram638 box12112_25_gram639
private theorem box12112_25_gram637_checked : box12112_25_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram637_run box12112_25_gram637_left_eq box12112_25_gram637_right_eq box12112_25_gram638_checked box12112_25_gram639_checked

def box12112_25_gram631 : Tree 12 := .split 0 0x0 3 6 (31491043460220) box12112_25_gram632 box12112_25_gram637
private theorem box12112_25_gram631_checked : box12112_25_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram631_run box12112_25_gram631_left_eq box12112_25_gram631_right_eq box12112_25_gram632_checked box12112_25_gram637_checked

private def box12112_25_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram630_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram642_run0 : Option (Grid 12) := box12112_25_gram642_run0Rows.map Grid.ofRows
private theorem box12112_25_gram642_run0_eq : (box12112_25_gram630_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram642_run0 := by decide +kernel

private theorem box12112_25_gram642_run : box12112_25_gram630_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram642_run0 :=
  box12112_25_gram642_run0_eq

def box12112_25_gram642 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram642_checked : box12112_25_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram642_run (by decide +kernel)

def box12112_25_gram630 : Tree 12 := .split 0 0x0 2 3 (43113619790621) box12112_25_gram631 box12112_25_gram642
private theorem box12112_25_gram630_checked : box12112_25_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram630_run box12112_25_gram630_left_eq box12112_25_gram630_right_eq box12112_25_gram631_checked box12112_25_gram642_checked

def box12112_25_gram628 : Tree 12 := .split 0 0x0 2 8 (-185908604231445) box12112_25_gram629 box12112_25_gram630
private theorem box12112_25_gram628_checked : box12112_25_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram627_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram628_run box12112_25_gram628_left_eq box12112_25_gram628_right_eq box12112_25_gram629_checked box12112_25_gram630_checked

private theorem box12112_25_gram643_run : box12112_25_gram627_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram627_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram627_right

private def box12112_25_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram627_right 0 0 2 8 (-185908604231445) false).map Grid.toRows)
private def box12112_25_gram643_left : Option (Grid 12) := box12112_25_gram643_leftRows.map Grid.ofRows
private theorem box12112_25_gram643_left_eq : splitChild? row12112Orientation.signs box12112_25_gram627_right 0 0 2 8 (-185908604231445) false = box12112_25_gram643_left := by decide +kernel

private def box12112_25_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram627_right 0 0 2 8 (-185908604231445) true).map Grid.toRows)
private def box12112_25_gram643_right : Option (Grid 12) := box12112_25_gram643_rightRows.map Grid.ofRows
private theorem box12112_25_gram643_right_eq : splitChild? row12112Orientation.signs box12112_25_gram627_right 0 0 2 8 (-185908604231445) true = box12112_25_gram643_right := by decide +kernel

private def box12112_25_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram643_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram644_run0 : Option (Grid 12) := box12112_25_gram644_run0Rows.map Grid.ofRows
private theorem box12112_25_gram644_run0_eq : (box12112_25_gram643_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram644_run0 := by decide +kernel

private theorem box12112_25_gram644_run : box12112_25_gram643_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram644_run0 :=
  box12112_25_gram644_run0_eq

def box12112_25_gram644 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram644_checked : box12112_25_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram644_run (by decide +kernel)

private theorem box12112_25_gram645_run : box12112_25_gram643_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram643_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram643_right

private def box12112_25_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram643_right 0 0 2 3 (43127652710852) false).map Grid.toRows)
private def box12112_25_gram645_left : Option (Grid 12) := box12112_25_gram645_leftRows.map Grid.ofRows
private theorem box12112_25_gram645_left_eq : splitChild? row12112Orientation.signs box12112_25_gram643_right 0 0 2 3 (43127652710852) false = box12112_25_gram645_left := by decide +kernel

private def box12112_25_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram643_right 0 0 2 3 (43127652710852) true).map Grid.toRows)
private def box12112_25_gram645_right : Option (Grid 12) := box12112_25_gram645_rightRows.map Grid.ofRows
private theorem box12112_25_gram645_right_eq : splitChild? row12112Orientation.signs box12112_25_gram643_right 0 0 2 3 (43127652710852) true = box12112_25_gram645_right := by decide +kernel

private def box12112_25_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram645_left.bind (run row12112Orientation.signs 4 0x7283516265322130))).map Grid.toRows)
private def box12112_25_gram646_run0 : Option (Grid 12) := box12112_25_gram646_run0Rows.map Grid.ofRows
private theorem box12112_25_gram646_run0_eq : (box12112_25_gram645_left.bind (run row12112Orientation.signs 4 0x7283516265322130)) = box12112_25_gram646_run0 := by decide +kernel

private theorem box12112_25_gram646_run : box12112_25_gram645_left.bind (run row12112Orientation.signs 4 0x7283516265322130) = box12112_25_gram646_run0 :=
  box12112_25_gram646_run0_eq

private def box12112_25_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram646_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram646_left : Option (Grid 12) := box12112_25_gram646_leftRows.map Grid.ofRows
private theorem box12112_25_gram646_left_eq : splitChild? row12112Orientation.signs box12112_25_gram646_run0 0 0 3 6 (55104310989342) false = box12112_25_gram646_left := by decide +kernel

private def box12112_25_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram646_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram646_right : Option (Grid 12) := box12112_25_gram646_rightRows.map Grid.ofRows
private theorem box12112_25_gram646_right_eq : splitChild? row12112Orientation.signs box12112_25_gram646_run0 0 0 3 6 (55104310989342) true = box12112_25_gram646_right := by decide +kernel

private def box12112_25_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram646_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_25_gram647_run0 : Option (Grid 12) := box12112_25_gram647_run0Rows.map Grid.ofRows
private theorem box12112_25_gram647_run0_eq : (box12112_25_gram646_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_25_gram647_run0 := by decide +kernel

private theorem box12112_25_gram647_run : box12112_25_gram646_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_25_gram647_run0 :=
  box12112_25_gram647_run0_eq

private def box12112_25_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram647_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram647_left : Option (Grid 12) := box12112_25_gram647_leftRows.map Grid.ofRows
private theorem box12112_25_gram647_left_eq : splitChild? row12112Orientation.signs box12112_25_gram647_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram647_left := by decide +kernel

private def box12112_25_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram647_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram647_right : Option (Grid 12) := box12112_25_gram647_rightRows.map Grid.ofRows
private theorem box12112_25_gram647_right_eq : splitChild? row12112Orientation.signs box12112_25_gram647_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram647_right := by decide +kernel

private def box12112_25_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram647_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram648_run0 : Option (Grid 12) := box12112_25_gram648_run0Rows.map Grid.ofRows
private theorem box12112_25_gram648_run0_eq : (box12112_25_gram647_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram648_run0 := by decide +kernel

private theorem box12112_25_gram648_run : box12112_25_gram647_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram648_run0 :=
  box12112_25_gram648_run0_eq

def box12112_25_gram648 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram648_checked : box12112_25_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram648_run (by decide +kernel)

private def box12112_25_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram647_right.bind (run row12112Orientation.signs 16 0x72857563b26376b2b372b263b372b263b37272857563b2637632516353825082))).map Grid.toRows)
private def box12112_25_gram649_run0 : Option (Grid 12) := box12112_25_gram649_run0Rows.map Grid.ofRows
private theorem box12112_25_gram649_run0_eq : (box12112_25_gram647_right.bind (run row12112Orientation.signs 16 0x72857563b26376b2b372b263b372b263b37272857563b2637632516353825082)) = box12112_25_gram649_run0 := by decide +kernel

private theorem box12112_25_gram649_run : box12112_25_gram647_right.bind (run row12112Orientation.signs 16 0x72857563b26376b2b372b263b372b263b37272857563b2637632516353825082) = box12112_25_gram649_run0 :=
  box12112_25_gram649_run0_eq

private def box12112_25_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram649_run0 0 0 2 3 (35131318530965) false).map Grid.toRows)
private def box12112_25_gram649_left : Option (Grid 12) := box12112_25_gram649_leftRows.map Grid.ofRows
private theorem box12112_25_gram649_left_eq : splitChild? row12112Orientation.signs box12112_25_gram649_run0 0 0 2 3 (35131318530965) false = box12112_25_gram649_left := by decide +kernel

private def box12112_25_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram649_run0 0 0 2 3 (35131318530965) true).map Grid.toRows)
private def box12112_25_gram649_right : Option (Grid 12) := box12112_25_gram649_rightRows.map Grid.ofRows
private theorem box12112_25_gram649_right_eq : splitChild? row12112Orientation.signs box12112_25_gram649_run0 0 0 2 3 (35131318530965) true = box12112_25_gram649_right := by decide +kernel

private def box12112_25_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram649_left.bind (run row12112Orientation.signs 32 0x51bab1a4b132a132a3b5a285b1a4b563b372a152b4324310a2b8a3b7a8b5a7b5a365b563b263a7b2b372b8327532653242514051421054ba72857283b5637563b263516350635382b3726532613251322130))).map Grid.toRows)
private def box12112_25_gram650_run0 : Option (Grid 12) := box12112_25_gram650_run0Rows.map Grid.ofRows
private theorem box12112_25_gram650_run0_eq : (box12112_25_gram649_left.bind (run row12112Orientation.signs 32 0x51bab1a4b132a132a3b5a285b1a4b563b372a152b4324310a2b8a3b7a8b5a7b5a365b563b263a7b2b372b8327532653242514051421054ba72857283b5637563b263516350635382b3726532613251322130)) = box12112_25_gram650_run0 := by decide +kernel

private def box12112_25_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram650_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b132a132a3b5a285b1a4b563b372))).map Grid.toRows)
private def box12112_25_gram650_run32 : Option (Grid 12) := box12112_25_gram650_run32Rows.map Grid.ofRows
private theorem box12112_25_gram650_run32_eq : (box12112_25_gram650_run0.bind (run row12112Orientation.signs 9 0x51bab1a4b132a132a3b5a285b1a4b563b372)) = box12112_25_gram650_run32 := by decide +kernel

private theorem box12112_25_gram650_run : box12112_25_gram649_left.bind (run row12112Orientation.signs 41 0x51bab1a4b132a132a3b5a285b1a4b563b372a152b4324310a2b8a3b7a8b5a7b5a365b563b263a7b2b372b8327532653242514051421054ba72857283b5637563b263516350635382b3726532613251322130) = box12112_25_gram650_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51bab1a4b132a132a3b5a285b1a4b563b372a152b4324310a2b8a3b7a8b5a7b5a365b563b263a7b2b372b8327532653242514051421054ba72857283b5637563b263516350635382b3726532613251322130 box12112_25_gram650_run0_eq (box12112_25_gram650_run32_eq)

def box12112_25_gram650 : Tree 12 := .close 41 0x51bab1a4b132a132a3b5a285b1a4b563b372a152b4324310a2b8a3b7a8b5a7b5a365b563b263a7b2b372b8327532653242514051421054ba72857283b5637563b263516350635382b3726532613251322130
private theorem box12112_25_gram650_checked : box12112_25_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram650_run (by decide +kernel)

private def box12112_25_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram649_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram651_run0 : Option (Grid 12) := box12112_25_gram651_run0Rows.map Grid.ofRows
private theorem box12112_25_gram651_run0_eq : (box12112_25_gram649_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram651_run0 := by decide +kernel

private theorem box12112_25_gram651_run : box12112_25_gram649_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram651_run0 :=
  box12112_25_gram651_run0_eq

def box12112_25_gram651 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram651_checked : box12112_25_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram651_run (by decide +kernel)

def box12112_25_gram649 : Tree 12 := .split 16 0x72857563b26376b2b372b263b372b263b37272857563b2637632516353825082 2 3 (35131318530965) box12112_25_gram650 box12112_25_gram651
private theorem box12112_25_gram649_checked : box12112_25_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram649_run box12112_25_gram649_left_eq box12112_25_gram649_right_eq box12112_25_gram650_checked box12112_25_gram651_checked

def box12112_25_gram647 : Tree 12 := .split 1 0x6132 2 8 (-174567631382848) box12112_25_gram648 box12112_25_gram649
private theorem box12112_25_gram647_checked : box12112_25_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram646_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram647_run box12112_25_gram647_left_eq box12112_25_gram647_right_eq box12112_25_gram648_checked box12112_25_gram649_checked

private def box12112_25_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram646_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_25_gram652_run0 : Option (Grid 12) := box12112_25_gram652_run0Rows.map Grid.ofRows
private theorem box12112_25_gram652_run0_eq : (box12112_25_gram646_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_25_gram652_run0 := by decide +kernel

private theorem box12112_25_gram652_run : box12112_25_gram646_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_25_gram652_run0 :=
  box12112_25_gram652_run0_eq

private def box12112_25_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram652_run0 0 0 2 8 (-174567631382848) false).map Grid.toRows)
private def box12112_25_gram652_left : Option (Grid 12) := box12112_25_gram652_leftRows.map Grid.ofRows
private theorem box12112_25_gram652_left_eq : splitChild? row12112Orientation.signs box12112_25_gram652_run0 0 0 2 8 (-174567631382848) false = box12112_25_gram652_left := by decide +kernel

private def box12112_25_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram652_run0 0 0 2 8 (-174567631382848) true).map Grid.toRows)
private def box12112_25_gram652_right : Option (Grid 12) := box12112_25_gram652_rightRows.map Grid.ofRows
private theorem box12112_25_gram652_right_eq : splitChild? row12112Orientation.signs box12112_25_gram652_run0 0 0 2 8 (-174567631382848) true = box12112_25_gram652_right := by decide +kernel

private def box12112_25_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram652_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram653_run0 : Option (Grid 12) := box12112_25_gram653_run0Rows.map Grid.ofRows
private theorem box12112_25_gram653_run0_eq : (box12112_25_gram652_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram653_run0 := by decide +kernel

private theorem box12112_25_gram653_run : box12112_25_gram652_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram653_run0 :=
  box12112_25_gram653_run0_eq

def box12112_25_gram653 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram653_checked : box12112_25_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram652_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram653_run (by decide +kernel)

private def box12112_25_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram652_right.bind (run row12112Orientation.signs 32 0xa28572857563b26376b2b372a8b57285b5637563b26376b2b372b83272857563b26376b2b37272857563b26376b2b372b263b37272857563b26351635382b3727632))).map Grid.toRows)
private def box12112_25_gram654_run0 : Option (Grid 12) := box12112_25_gram654_run0Rows.map Grid.ofRows
private theorem box12112_25_gram654_run0_eq : (box12112_25_gram652_right.bind (run row12112Orientation.signs 32 0xa28572857563b26376b2b372a8b57285b5637563b26376b2b372b83272857563b26376b2b37272857563b26376b2b372b263b37272857563b26351635382b3727632)) = box12112_25_gram654_run0 := by decide +kernel

private def box12112_25_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram654_run0.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_25_gram654_run32 : Option (Grid 12) := box12112_25_gram654_run32Rows.map Grid.ofRows
private theorem box12112_25_gram654_run32_eq : (box12112_25_gram654_run0.bind (run row12112Orientation.signs 1 0xa285)) = box12112_25_gram654_run32 := by decide +kernel

private theorem box12112_25_gram654_run : box12112_25_gram652_right.bind (run row12112Orientation.signs 33 0xa28572857563b26376b2b372a8b57285b5637563b26376b2b372b83272857563b26376b2b37272857563b26376b2b372b263b37272857563b26351635382b3727632) = box12112_25_gram654_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xa28572857563b26376b2b372a8b57285b5637563b26376b2b372b83272857563b26376b2b37272857563b26376b2b372b263b37272857563b26351635382b3727632 box12112_25_gram654_run0_eq (box12112_25_gram654_run32_eq)

private def box12112_25_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram654_run32 0 0 2 3 (35131318530965) false).map Grid.toRows)
private def box12112_25_gram654_left : Option (Grid 12) := box12112_25_gram654_leftRows.map Grid.ofRows
private theorem box12112_25_gram654_left_eq : splitChild? row12112Orientation.signs box12112_25_gram654_run32 0 0 2 3 (35131318530965) false = box12112_25_gram654_left := by decide +kernel

private def box12112_25_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram654_run32 0 0 2 3 (35131318530965) true).map Grid.toRows)
private def box12112_25_gram654_right : Option (Grid 12) := box12112_25_gram654_rightRows.map Grid.ofRows
private theorem box12112_25_gram654_right_eq : splitChild? row12112Orientation.signs box12112_25_gram654_run32 0 0 2 3 (35131318530965) true = box12112_25_gram654_right := by decide +kernel

private def box12112_25_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram654_left.bind (run row12112Orientation.signs 31 0x51bab563b372b132a132a3b8a2b8a8b5a3b5b1a5a285b873b563b263b372a132a3b8a3b6a8b5b873b563b263a6b25382b372a172b3626532713251322130))).map Grid.toRows)
private def box12112_25_gram655_run0 : Option (Grid 12) := box12112_25_gram655_run0Rows.map Grid.ofRows
private theorem box12112_25_gram655_run0_eq : (box12112_25_gram654_left.bind (run row12112Orientation.signs 31 0x51bab563b372b132a132a3b8a2b8a8b5a3b5b1a5a285b873b563b263b372a132a3b8a3b6a8b5b873b563b263a6b25382b372a172b3626532713251322130)) = box12112_25_gram655_run0 := by decide +kernel

private theorem box12112_25_gram655_run : box12112_25_gram654_left.bind (run row12112Orientation.signs 31 0x51bab563b372b132a132a3b8a2b8a8b5a3b5b1a5a285b873b563b263b372a132a3b8a3b6a8b5b873b563b263a6b25382b372a172b3626532713251322130) = box12112_25_gram655_run0 :=
  box12112_25_gram655_run0_eq

def box12112_25_gram655 : Tree 12 := .close 31 0x51bab563b372b132a132a3b8a2b8a8b5a3b5b1a5a285b873b563b263b372a132a3b8a3b6a8b5b873b563b263a6b25382b372a172b3626532713251322130
private theorem box12112_25_gram655_checked : box12112_25_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram654_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram655_run (by decide +kernel)

private def box12112_25_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram654_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram656_run0 : Option (Grid 12) := box12112_25_gram656_run0Rows.map Grid.ofRows
private theorem box12112_25_gram656_run0_eq : (box12112_25_gram654_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram656_run0 := by decide +kernel

private theorem box12112_25_gram656_run : box12112_25_gram654_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram656_run0 :=
  box12112_25_gram656_run0_eq

def box12112_25_gram656 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram656_checked : box12112_25_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram654_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram656_run (by decide +kernel)

def box12112_25_gram654 : Tree 12 := .split 33 0xa28572857563b26376b2b372a8b57285b5637563b26376b2b372b83272857563b26376b2b37272857563b26376b2b372b263b37272857563b26351635382b3727632 2 3 (35131318530965) box12112_25_gram655 box12112_25_gram656
private theorem box12112_25_gram654_checked : box12112_25_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram652_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram654_run box12112_25_gram654_left_eq box12112_25_gram654_right_eq box12112_25_gram655_checked box12112_25_gram656_checked

def box12112_25_gram652 : Tree 12 := .split 1 0x6132 2 8 (-174567631382848) box12112_25_gram653 box12112_25_gram654
private theorem box12112_25_gram652_checked : box12112_25_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram646_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram652_run box12112_25_gram652_left_eq box12112_25_gram652_right_eq box12112_25_gram653_checked box12112_25_gram654_checked

def box12112_25_gram646 : Tree 12 := .split 4 0x7283516265322130 3 6 (55104310989342) box12112_25_gram647 box12112_25_gram652
private theorem box12112_25_gram646_checked : box12112_25_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram645_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram646_run box12112_25_gram646_left_eq box12112_25_gram646_right_eq box12112_25_gram647_checked box12112_25_gram652_checked

private def box12112_25_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram645_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram657_run0 : Option (Grid 12) := box12112_25_gram657_run0Rows.map Grid.ofRows
private theorem box12112_25_gram657_run0_eq : (box12112_25_gram645_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram657_run0 := by decide +kernel

private theorem box12112_25_gram657_run : box12112_25_gram645_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram657_run0 :=
  box12112_25_gram657_run0_eq

def box12112_25_gram657 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram657_checked : box12112_25_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram645_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram657_run (by decide +kernel)

def box12112_25_gram645 : Tree 12 := .split 0 0x0 2 3 (43127652710852) box12112_25_gram646 box12112_25_gram657
private theorem box12112_25_gram645_checked : box12112_25_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram643_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram645_run box12112_25_gram645_left_eq box12112_25_gram645_right_eq box12112_25_gram646_checked box12112_25_gram657_checked

def box12112_25_gram643 : Tree 12 := .split 0 0x0 2 8 (-185908604231445) box12112_25_gram644 box12112_25_gram645
private theorem box12112_25_gram643_checked : box12112_25_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram627_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram643_run box12112_25_gram643_left_eq box12112_25_gram643_right_eq box12112_25_gram644_checked box12112_25_gram645_checked

def box12112_25_gram627 : Tree 12 := .split 0 0x0 3 6 (43297677224781) box12112_25_gram628 box12112_25_gram643
theorem box12112_25_gram627_checked : box12112_25_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram626_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram627_run box12112_25_gram627_left_eq box12112_25_gram627_right_eq box12112_25_gram628_checked box12112_25_gram643_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

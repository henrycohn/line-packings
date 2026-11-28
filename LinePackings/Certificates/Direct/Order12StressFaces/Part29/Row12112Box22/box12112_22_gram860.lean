module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram800_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_22_gram860_run0 : Option (Grid 12) := box12112_22_gram860_run0Rows.map Grid.ofRows
private theorem box12112_22_gram860_run0_eq : (box12112_22_gram800_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_22_gram860_run0 := by decide +kernel

private theorem box12112_22_gram860_run : box12112_22_gram800_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_22_gram860_run0 :=
  box12112_22_gram860_run0_eq

private def box12112_22_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram860_run0 0 0 2 8 (-71131076820884) false).map Grid.toRows)
private def box12112_22_gram860_left : Option (Grid 12) := box12112_22_gram860_leftRows.map Grid.ofRows
private theorem box12112_22_gram860_left_eq : splitChild? row12112Orientation.signs box12112_22_gram860_run0 0 0 2 8 (-71131076820884) false = box12112_22_gram860_left := by decide +kernel

private def box12112_22_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram860_run0 0 0 2 8 (-71131076820884) true).map Grid.toRows)
private def box12112_22_gram860_right : Option (Grid 12) := box12112_22_gram860_rightRows.map Grid.ofRows
private theorem box12112_22_gram860_right_eq : splitChild? row12112Orientation.signs box12112_22_gram860_run0 0 0 2 8 (-71131076820884) true = box12112_22_gram860_right := by decide +kernel

private def box12112_22_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram860_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_22_gram861_run0 : Option (Grid 12) := box12112_22_gram861_run0Rows.map Grid.ofRows
private theorem box12112_22_gram861_run0_eq : (box12112_22_gram860_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_22_gram861_run0 := by decide +kernel

private theorem box12112_22_gram861_run : box12112_22_gram860_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_22_gram861_run0 :=
  box12112_22_gram861_run0_eq

private def box12112_22_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_run0 0 0 2 3 (57612450279459) false).map Grid.toRows)
private def box12112_22_gram861_left : Option (Grid 12) := box12112_22_gram861_leftRows.map Grid.ofRows
private theorem box12112_22_gram861_left_eq : splitChild? row12112Orientation.signs box12112_22_gram861_run0 0 0 2 3 (57612450279459) false = box12112_22_gram861_left := by decide +kernel

private def box12112_22_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_run0 0 0 2 3 (57612450279459) true).map Grid.toRows)
private def box12112_22_gram861_right : Option (Grid 12) := box12112_22_gram861_rightRows.map Grid.ofRows
private theorem box12112_22_gram861_right_eq : splitChild? row12112Orientation.signs box12112_22_gram861_run0 0 0 2 3 (57612450279459) true = box12112_22_gram861_right := by decide +kernel

private theorem box12112_22_gram862_run : box12112_22_gram861_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram861_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram861_left

private def box12112_22_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_left 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram862_left : Option (Grid 12) := box12112_22_gram862_leftRows.map Grid.ofRows
private theorem box12112_22_gram862_left_eq : splitChild? row12112Orientation.signs box12112_22_gram861_left 0 0 3 6 (89527927366841) false = box12112_22_gram862_left := by decide +kernel

private def box12112_22_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_left 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram862_right : Option (Grid 12) := box12112_22_gram862_rightRows.map Grid.ofRows
private theorem box12112_22_gram862_right_eq : splitChild? row12112Orientation.signs box12112_22_gram861_left 0 0 3 6 (89527927366841) true = box12112_22_gram862_right := by decide +kernel

private def box12112_22_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram862_left.bind (run row12112Orientation.signs 9 0x803232808230328680628652863265326032))).map Grid.toRows)
private def box12112_22_gram863_run0 : Option (Grid 12) := box12112_22_gram863_run0Rows.map Grid.ofRows
private theorem box12112_22_gram863_run0_eq : (box12112_22_gram862_left.bind (run row12112Orientation.signs 9 0x803232808230328680628652863265326032)) = box12112_22_gram863_run0 := by decide +kernel

private theorem box12112_22_gram863_run : box12112_22_gram862_left.bind (run row12112Orientation.signs 9 0x803232808230328680628652863265326032) = box12112_22_gram863_run0 :=
  box12112_22_gram863_run0_eq

def box12112_22_gram863 : Tree 12 := .close 9 0x803232808230328680628652863265326032
private theorem box12112_22_gram863_checked : box12112_22_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram862_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram863_run (by decide +kernel)

private def box12112_22_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram862_right.bind (run row12112Orientation.signs 10 0x32b77283b2637263b362728576837563b2636532))).map Grid.toRows)
private def box12112_22_gram864_run0 : Option (Grid 12) := box12112_22_gram864_run0Rows.map Grid.ofRows
private theorem box12112_22_gram864_run0_eq : (box12112_22_gram862_right.bind (run row12112Orientation.signs 10 0x32b77283b2637263b362728576837563b2636532)) = box12112_22_gram864_run0 := by decide +kernel

private theorem box12112_22_gram864_run : box12112_22_gram862_right.bind (run row12112Orientation.signs 10 0x32b77283b2637263b362728576837563b2636532) = box12112_22_gram864_run0 :=
  box12112_22_gram864_run0_eq

def box12112_22_gram864 : Tree 12 := .close 10 0x32b77283b2637263b362728576837563b2636532
private theorem box12112_22_gram864_checked : box12112_22_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram862_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram864_run (by decide +kernel)

def box12112_22_gram862 : Tree 12 := .split 0 0x0 3 6 (89527927366841) box12112_22_gram863 box12112_22_gram864
private theorem box12112_22_gram862_checked : box12112_22_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram861_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram862_run box12112_22_gram862_left_eq box12112_22_gram862_right_eq box12112_22_gram863_checked box12112_22_gram864_checked

private theorem box12112_22_gram865_run : box12112_22_gram861_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram861_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram861_right

private def box12112_22_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_right 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram865_left : Option (Grid 12) := box12112_22_gram865_leftRows.map Grid.ofRows
private theorem box12112_22_gram865_left_eq : splitChild? row12112Orientation.signs box12112_22_gram861_right 0 0 3 6 (89527927366841) false = box12112_22_gram865_left := by decide +kernel

private def box12112_22_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram861_right 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram865_right : Option (Grid 12) := box12112_22_gram865_rightRows.map Grid.ofRows
private theorem box12112_22_gram865_right_eq : splitChild? row12112Orientation.signs box12112_22_gram861_right 0 0 3 6 (89527927366841) true = box12112_22_gram865_right := by decide +kernel

private def box12112_22_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram865_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032))).map Grid.toRows)
private def box12112_22_gram866_run0 : Option (Grid 12) := box12112_22_gram866_run0Rows.map Grid.ofRows
private theorem box12112_22_gram866_run0_eq : (box12112_22_gram865_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032)) = box12112_22_gram866_run0 := by decide +kernel

private theorem box12112_22_gram866_run : box12112_22_gram865_left.bind (run row12112Orientation.signs 6 0x756351207683506365326032) = box12112_22_gram866_run0 :=
  box12112_22_gram866_run0_eq

private def box12112_22_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram866_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram866_left : Option (Grid 12) := box12112_22_gram866_leftRows.map Grid.ofRows
private theorem box12112_22_gram866_left_eq : splitChild? row12112Orientation.signs box12112_22_gram866_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram866_left := by decide +kernel

private def box12112_22_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram866_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram866_right : Option (Grid 12) := box12112_22_gram866_rightRows.map Grid.ofRows
private theorem box12112_22_gram866_right_eq : splitChild? row12112Orientation.signs box12112_22_gram866_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram866_right := by decide +kernel

private def box12112_22_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram866_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_22_gram867_run0 : Option (Grid 12) := box12112_22_gram867_run0Rows.map Grid.ofRows
private theorem box12112_22_gram867_run0_eq : (box12112_22_gram866_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_22_gram867_run0 := by decide +kernel

private theorem box12112_22_gram867_run : box12112_22_gram866_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_22_gram867_run0 :=
  box12112_22_gram867_run0_eq

private def box12112_22_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram867_run0 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram867_left : Option (Grid 12) := box12112_22_gram867_leftRows.map Grid.ofRows
private theorem box12112_22_gram867_left_eq : splitChild? row12112Orientation.signs box12112_22_gram867_run0 0 0 2 3 (73670690216640) false = box12112_22_gram867_left := by decide +kernel

private def box12112_22_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram867_run0 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram867_right : Option (Grid 12) := box12112_22_gram867_rightRows.map Grid.ofRows
private theorem box12112_22_gram867_right_eq : splitChild? row12112Orientation.signs box12112_22_gram867_run0 0 0 2 3 (73670690216640) true = box12112_22_gram867_right := by decide +kernel

private def box12112_22_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram867_left.bind (run row12112Orientation.signs 32 0xb194b963b45343b2b37293629162b532b1324381b38754964296b98695865386928632868465b863b263816363826182b3728632813286738173763265327132b1607283b2637263b063538261322130))).map Grid.toRows)
private def box12112_22_gram868_run0 : Option (Grid 12) := box12112_22_gram868_run0Rows.map Grid.ofRows
private theorem box12112_22_gram868_run0_eq : (box12112_22_gram867_left.bind (run row12112Orientation.signs 32 0xb194b963b45343b2b37293629162b532b1324381b38754964296b98695865386928632868465b863b263816363826182b3728632813286738173763265327132b1607283b2637263b063538261322130)) = box12112_22_gram868_run0 := by decide +kernel

private def box12112_22_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram868_run0.bind (run row12112Orientation.signs 8 0xb194b963b45343b2b37293629162b532))).map Grid.toRows)
private def box12112_22_gram868_run32 : Option (Grid 12) := box12112_22_gram868_run32Rows.map Grid.ofRows
private theorem box12112_22_gram868_run32_eq : (box12112_22_gram868_run0.bind (run row12112Orientation.signs 8 0xb194b963b45343b2b37293629162b532)) = box12112_22_gram868_run32 := by decide +kernel

private theorem box12112_22_gram868_run : box12112_22_gram867_left.bind (run row12112Orientation.signs 40 0xb194b963b45343b2b37293629162b532b1324381b38754964296b98695865386928632868465b863b263816363826182b3728632813286738173763265327132b1607283b2637263b063538261322130) = box12112_22_gram868_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb194b963b45343b2b37293629162b532b1324381b38754964296b98695865386928632868465b863b263816363826182b3728632813286738173763265327132b1607283b2637263b063538261322130 box12112_22_gram868_run0_eq (box12112_22_gram868_run32_eq)

def box12112_22_gram868 : Tree 12 := .close 40 0xb194b963b45343b2b37293629162b532b1324381b38754964296b98695865386928632868465b863b263816363826182b3728632813286738173763265327132b1607283b2637263b063538261322130
private theorem box12112_22_gram868_checked : box12112_22_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram868_run (by decide +kernel)

private def box12112_22_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram867_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130))).map Grid.toRows)
private def box12112_22_gram869_run0 : Option (Grid 12) := box12112_22_gram869_run0Rows.map Grid.ofRows
private theorem box12112_22_gram869_run0_eq : (box12112_22_gram867_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130)) = box12112_22_gram869_run0 := by decide +kernel

private theorem box12112_22_gram869_run : box12112_22_gram867_right.bind (run row12112Orientation.signs 6 0x9271b1607263b06361322130) = box12112_22_gram869_run0 :=
  box12112_22_gram869_run0_eq

private def box12112_22_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram869_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram869_left : Option (Grid 12) := box12112_22_gram869_leftRows.map Grid.ofRows
private theorem box12112_22_gram869_left_eq : splitChild? row12112Orientation.signs box12112_22_gram869_run0 0 0 3 6 (77677080496701) false = box12112_22_gram869_left := by decide +kernel

private def box12112_22_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram869_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram869_right : Option (Grid 12) := box12112_22_gram869_rightRows.map Grid.ofRows
private theorem box12112_22_gram869_right_eq : splitChild? row12112Orientation.signs box12112_22_gram869_run0 0 0 3 6 (77677080496701) true = box12112_22_gram869_right := by decide +kernel

private def box12112_22_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram869_left.bind (run row12112Orientation.signs 22 0xb263b372b263b37243914210b263b3729362927140317285756372634391a1947683b2639362916265326132))).map Grid.toRows)
private def box12112_22_gram870_run0 : Option (Grid 12) := box12112_22_gram870_run0Rows.map Grid.ofRows
private theorem box12112_22_gram870_run0_eq : (box12112_22_gram869_left.bind (run row12112Orientation.signs 22 0xb263b372b263b37243914210b263b3729362927140317285756372634391a1947683b2639362916265326132)) = box12112_22_gram870_run0 := by decide +kernel

private theorem box12112_22_gram870_run : box12112_22_gram869_left.bind (run row12112Orientation.signs 22 0xb263b372b263b37243914210b263b3729362927140317285756372634391a1947683b2639362916265326132) = box12112_22_gram870_run0 :=
  box12112_22_gram870_run0_eq

private def box12112_22_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram870_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram870_left : Option (Grid 12) := box12112_22_gram870_leftRows.map Grid.ofRows
private theorem box12112_22_gram870_left_eq : splitChild? row12112Orientation.signs box12112_22_gram870_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram870_left := by decide +kernel

private def box12112_22_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram870_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram870_right : Option (Grid 12) := box12112_22_gram870_rightRows.map Grid.ofRows
private theorem box12112_22_gram870_right_eq : splitChild? row12112Orientation.signs box12112_22_gram870_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram870_right := by decide +kernel

private def box12112_22_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram870_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_22_gram871_run0 : Option (Grid 12) := box12112_22_gram871_run0Rows.map Grid.ofRows
private theorem box12112_22_gram871_run0_eq : (box12112_22_gram870_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_22_gram871_run0 := by decide +kernel

private theorem box12112_22_gram871_run : box12112_22_gram870_left.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_22_gram871_run0 :=
  box12112_22_gram871_run0_eq

private def box12112_22_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram871_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram871_left : Option (Grid 12) := box12112_22_gram871_leftRows.map Grid.ofRows
private theorem box12112_22_gram871_left_eq : splitChild? row12112Orientation.signs box12112_22_gram871_run0 0 0 2 3 (81699810185230) false = box12112_22_gram871_left := by decide +kernel

private def box12112_22_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram871_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram871_right : Option (Grid 12) := box12112_22_gram871_rightRows.map Grid.ofRows
private theorem box12112_22_gram871_right_eq : splitChild? row12112Orientation.signs box12112_22_gram871_run0 0 0 2 3 (81699810185230) true = box12112_22_gram871_right := by decide +kernel

private def box12112_22_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram871_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b1726532713251329261a251a1947283b26372635382b3729162613251322130))).map Grid.toRows)
private def box12112_22_gram872_run0 : Option (Grid 12) := box12112_22_gram872_run0Rows.map Grid.ofRows
private theorem box12112_22_gram872_run0_eq : (box12112_22_gram871_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b1726532713251329261a251a1947283b26372635382b3729162613251322130)) = box12112_22_gram872_run0 := by decide +kernel

private theorem box12112_22_gram872_run : box12112_22_gram871_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a982b372b1726532713251329261a251a1947283b26372635382b3729162613251322130) = box12112_22_gram872_run0 :=
  box12112_22_gram872_run0_eq

def box12112_22_gram872 : Tree 12 := .close 21 0xb1a5a194b563a982b372b1726532713251329261a251a1947283b26372635382b3729162613251322130
private theorem box12112_22_gram872_checked : box12112_22_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram871_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram872_run (by decide +kernel)

private def box12112_22_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram871_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4324321643042307285b263403175214321421072834253b372513260322130))).map Grid.toRows)
private def box12112_22_gram873_run0 : Option (Grid 12) := box12112_22_gram873_run0Rows.map Grid.ofRows
private theorem box12112_22_gram873_run0_eq : (box12112_22_gram871_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4324321643042307285b263403175214321421072834253b372513260322130)) = box12112_22_gram873_run0 := by decide +kernel

private theorem box12112_22_gram873_run : box12112_22_gram871_right.bind (run row12112Orientation.signs 20 0xb241b4214296b172b4324321643042307285b263403175214321421072834253b372513260322130) = box12112_22_gram873_run0 :=
  box12112_22_gram873_run0_eq

def box12112_22_gram873 : Tree 12 := .close 20 0xb241b4214296b172b4324321643042307285b263403175214321421072834253b372513260322130
private theorem box12112_22_gram873_checked : box12112_22_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram871_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram873_run (by decide +kernel)

def box12112_22_gram871 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (81699810185230) box12112_22_gram872 box12112_22_gram873
private theorem box12112_22_gram871_checked : box12112_22_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram871_run box12112_22_gram871_left_eq box12112_22_gram871_right_eq box12112_22_gram872_checked box12112_22_gram873_checked

private def box12112_22_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram870_right.bind (run row12112Orientation.signs 32 0xb1a4a194916464b3b372b172a142b4326432a2b142b1b4717421432142304210b1a57483b563b2638453b372b1726532713251324031432142857283b26365825382b372))).map Grid.toRows)
private def box12112_22_gram874_run0 : Option (Grid 12) := box12112_22_gram874_run0Rows.map Grid.ofRows
private theorem box12112_22_gram874_run0_eq : (box12112_22_gram870_right.bind (run row12112Orientation.signs 32 0xb1a4a194916464b3b372b172a142b4326432a2b142b1b4717421432142304210b1a57483b563b2638453b372b1726532713251324031432142857283b26365825382b372)) = box12112_22_gram874_run0 := by decide +kernel

private def box12112_22_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram874_run0.bind (run row12112Orientation.signs 2 0xb1a4a194))).map Grid.toRows)
private def box12112_22_gram874_run32 : Option (Grid 12) := box12112_22_gram874_run32Rows.map Grid.ofRows
private theorem box12112_22_gram874_run32_eq : (box12112_22_gram874_run0.bind (run row12112Orientation.signs 2 0xb1a4a194)) = box12112_22_gram874_run32 := by decide +kernel

private theorem box12112_22_gram874_run : box12112_22_gram870_right.bind (run row12112Orientation.signs 34 0xb1a4a194916464b3b372b172a142b4326432a2b142b1b4717421432142304210b1a57483b563b2638453b372b1726532713251324031432142857283b26365825382b372) = box12112_22_gram874_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4a194916464b3b372b172a142b4326432a2b142b1b4717421432142304210b1a57483b563b2638453b372b1726532713251324031432142857283b26365825382b372 box12112_22_gram874_run0_eq (box12112_22_gram874_run32_eq)

def box12112_22_gram874 : Tree 12 := .close 34 0xb1a4a194916464b3b372b172a142b4326432a2b142b1b4717421432142304210b1a57483b563b2638453b372b1726532713251324031432142857283b26365825382b372
private theorem box12112_22_gram874_checked : box12112_22_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram870_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram874_run (by decide +kernel)

def box12112_22_gram870 : Tree 12 := .split 22 0xb263b372b263b37243914210b263b3729362927140317285756372634391a1947683b2639362916265326132 2 8 (-105357406632723) box12112_22_gram871 box12112_22_gram874
private theorem box12112_22_gram870_checked : box12112_22_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram869_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram870_run box12112_22_gram870_left_eq box12112_22_gram870_right_eq box12112_22_gram871_checked box12112_22_gram874_checked

private def box12112_22_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram869_right.bind (run row12112Orientation.signs 25 0xb263b3724210b263b3724031b263b372439172857563b2637263b372936292717285a19476837563b2637263916265326132))).map Grid.toRows)
private def box12112_22_gram875_run0 : Option (Grid 12) := box12112_22_gram875_run0Rows.map Grid.ofRows
private theorem box12112_22_gram875_run0_eq : (box12112_22_gram869_right.bind (run row12112Orientation.signs 25 0xb263b3724210b263b3724031b263b372439172857563b2637263b372936292717285a19476837563b2637263916265326132)) = box12112_22_gram875_run0 := by decide +kernel

private theorem box12112_22_gram875_run : box12112_22_gram869_right.bind (run row12112Orientation.signs 25 0xb263b3724210b263b3724031b263b372439172857563b2637263b372936292717285a19476837563b2637263916265326132) = box12112_22_gram875_run0 :=
  box12112_22_gram875_run0_eq

private def box12112_22_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram875_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram875_left : Option (Grid 12) := box12112_22_gram875_leftRows.map Grid.ofRows
private theorem box12112_22_gram875_left_eq : splitChild? row12112Orientation.signs box12112_22_gram875_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram875_left := by decide +kernel

private def box12112_22_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram875_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram875_right : Option (Grid 12) := box12112_22_gram875_rightRows.map Grid.ofRows
private theorem box12112_22_gram875_right_eq : splitChild? row12112Orientation.signs box12112_22_gram875_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram875_right := by decide +kernel

private def box12112_22_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram875_left.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_22_gram876_run0 : Option (Grid 12) := box12112_22_gram876_run0Rows.map Grid.ofRows
private theorem box12112_22_gram876_run0_eq : (box12112_22_gram875_left.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_22_gram876_run0 := by decide +kernel

private theorem box12112_22_gram876_run : box12112_22_gram875_left.bind (run row12112Orientation.signs 2 0xb263b372) = box12112_22_gram876_run0 :=
  box12112_22_gram876_run0_eq

private def box12112_22_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram876_run0 0 0 2 3 (81699810185230) false).map Grid.toRows)
private def box12112_22_gram876_left : Option (Grid 12) := box12112_22_gram876_leftRows.map Grid.ofRows
private theorem box12112_22_gram876_left_eq : splitChild? row12112Orientation.signs box12112_22_gram876_run0 0 0 2 3 (81699810185230) false = box12112_22_gram876_left := by decide +kernel

private def box12112_22_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram876_run0 0 0 2 3 (81699810185230) true).map Grid.toRows)
private def box12112_22_gram876_right : Option (Grid 12) := box12112_22_gram876_rightRows.map Grid.ofRows
private theorem box12112_22_gram876_right_eq : splitChild? row12112Orientation.signs box12112_22_gram876_run0 0 0 2 3 (81699810185230) true = box12112_22_gram876_right := by decide +kernel

private def box12112_22_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram876_left.bind (run row12112Orientation.signs 25 0x615454b3b563b45343b2b372b3626532b43251326451435154ba7283b563b26372635382b3726532b4326132513243212130))).map Grid.toRows)
private def box12112_22_gram877_run0 : Option (Grid 12) := box12112_22_gram877_run0Rows.map Grid.ofRows
private theorem box12112_22_gram877_run0_eq : (box12112_22_gram876_left.bind (run row12112Orientation.signs 25 0x615454b3b563b45343b2b372b3626532b43251326451435154ba7283b563b26372635382b3726532b4326132513243212130)) = box12112_22_gram877_run0 := by decide +kernel

private theorem box12112_22_gram877_run : box12112_22_gram876_left.bind (run row12112Orientation.signs 25 0x615454b3b563b45343b2b372b3626532b43251326451435154ba7283b563b26372635382b3726532b4326132513243212130) = box12112_22_gram877_run0 :=
  box12112_22_gram877_run0_eq

def box12112_22_gram877 : Tree 12 := .close 25 0x615454b3b563b45343b2b372b3626532b43251326451435154ba7283b563b26372635382b3726532b4326132513243212130
private theorem box12112_22_gram877_checked : box12112_22_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram876_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram877_run (by decide +kernel)

private def box12112_22_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram876_right.bind (run row12112Orientation.signs 15 0xb241b4214296b172b43243216430423042107285b2636032403143212130))).map Grid.toRows)
private def box12112_22_gram878_run0 : Option (Grid 12) := box12112_22_gram878_run0Rows.map Grid.ofRows
private theorem box12112_22_gram878_run0_eq : (box12112_22_gram876_right.bind (run row12112Orientation.signs 15 0xb241b4214296b172b43243216430423042107285b2636032403143212130)) = box12112_22_gram878_run0 := by decide +kernel

private theorem box12112_22_gram878_run : box12112_22_gram876_right.bind (run row12112Orientation.signs 15 0xb241b4214296b172b43243216430423042107285b2636032403143212130) = box12112_22_gram878_run0 :=
  box12112_22_gram878_run0_eq

def box12112_22_gram878 : Tree 12 := .close 15 0xb241b4214296b172b43243216430423042107285b2636032403143212130
private theorem box12112_22_gram878_checked : box12112_22_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram876_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram878_run (by decide +kernel)

def box12112_22_gram876 : Tree 12 := .split 2 0xb263b372 2 3 (81699810185230) box12112_22_gram877 box12112_22_gram878
private theorem box12112_22_gram876_checked : box12112_22_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram875_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram876_run box12112_22_gram876_left_eq box12112_22_gram876_right_eq box12112_22_gram877_checked box12112_22_gram878_checked

private def box12112_22_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram875_right.bind (run row12112Orientation.signs 31 0x84628452643242b1b241b42142304210b1a58673b563b263b453b372b17276326532b4327132513240314321549642857283b563b263958265825382b372))).map Grid.toRows)
private def box12112_22_gram879_run0 : Option (Grid 12) := box12112_22_gram879_run0Rows.map Grid.ofRows
private theorem box12112_22_gram879_run0_eq : (box12112_22_gram875_right.bind (run row12112Orientation.signs 31 0x84628452643242b1b241b42142304210b1a58673b563b263b453b372b17276326532b4327132513240314321549642857283b563b263958265825382b372)) = box12112_22_gram879_run0 := by decide +kernel

private theorem box12112_22_gram879_run : box12112_22_gram875_right.bind (run row12112Orientation.signs 31 0x84628452643242b1b241b42142304210b1a58673b563b263b453b372b17276326532b4327132513240314321549642857283b563b263958265825382b372) = box12112_22_gram879_run0 :=
  box12112_22_gram879_run0_eq

def box12112_22_gram879 : Tree 12 := .close 31 0x84628452643242b1b241b42142304210b1a58673b563b263b453b372b17276326532b4327132513240314321549642857283b563b263958265825382b372
private theorem box12112_22_gram879_checked : box12112_22_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram875_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram879_run (by decide +kernel)

def box12112_22_gram875 : Tree 12 := .split 25 0xb263b3724210b263b3724031b263b372439172857563b2637263b372936292717285a19476837563b2637263916265326132 2 8 (-105357406632723) box12112_22_gram876 box12112_22_gram879
private theorem box12112_22_gram875_checked : box12112_22_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram869_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram875_run box12112_22_gram875_left_eq box12112_22_gram875_right_eq box12112_22_gram876_checked box12112_22_gram879_checked

def box12112_22_gram869 : Tree 12 := .split 6 0x9271b1607263b06361322130 3 6 (77677080496701) box12112_22_gram870 box12112_22_gram875
private theorem box12112_22_gram869_checked : box12112_22_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram867_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram869_run box12112_22_gram869_left_eq box12112_22_gram869_right_eq box12112_22_gram870_checked box12112_22_gram875_checked

def box12112_22_gram867 : Tree 12 := .split 1 0x7285 2 3 (73670690216640) box12112_22_gram868 box12112_22_gram869
private theorem box12112_22_gram867_checked : box12112_22_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram866_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram867_run box12112_22_gram867_left_eq box12112_22_gram867_right_eq box12112_22_gram868_checked box12112_22_gram869_checked

private def box12112_22_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram866_right.bind (run row12112Orientation.signs 10 0x9721728072302130928670837063806286528632))).map Grid.toRows)
private def box12112_22_gram880_run0 : Option (Grid 12) := box12112_22_gram880_run0Rows.map Grid.ofRows
private theorem box12112_22_gram880_run0_eq : (box12112_22_gram866_right.bind (run row12112Orientation.signs 10 0x9721728072302130928670837063806286528632)) = box12112_22_gram880_run0 := by decide +kernel

private theorem box12112_22_gram880_run : box12112_22_gram866_right.bind (run row12112Orientation.signs 10 0x9721728072302130928670837063806286528632) = box12112_22_gram880_run0 :=
  box12112_22_gram880_run0_eq

def box12112_22_gram880 : Tree 12 := .close 10 0x9721728072302130928670837063806286528632
private theorem box12112_22_gram880_checked : box12112_22_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram866_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram880_run (by decide +kernel)

def box12112_22_gram866 : Tree 12 := .split 6 0x756351207683506365326032 2 8 (-93948630028777) box12112_22_gram867 box12112_22_gram880
private theorem box12112_22_gram866_checked : box12112_22_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram865_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram866_run box12112_22_gram866_left_eq box12112_22_gram866_right_eq box12112_22_gram867_checked box12112_22_gram880_checked

private def box12112_22_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram865_right.bind (run row12112Orientation.signs 6 0x726376835063865265326032))).map Grid.toRows)
private def box12112_22_gram881_run0 : Option (Grid 12) := box12112_22_gram881_run0Rows.map Grid.ofRows
private theorem box12112_22_gram881_run0_eq : (box12112_22_gram865_right.bind (run row12112Orientation.signs 6 0x726376835063865265326032)) = box12112_22_gram881_run0 := by decide +kernel

private theorem box12112_22_gram881_run : box12112_22_gram865_right.bind (run row12112Orientation.signs 6 0x726376835063865265326032) = box12112_22_gram881_run0 :=
  box12112_22_gram881_run0_eq

private def box12112_22_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram881_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram881_left : Option (Grid 12) := box12112_22_gram881_leftRows.map Grid.ofRows
private theorem box12112_22_gram881_left_eq : splitChild? row12112Orientation.signs box12112_22_gram881_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram881_left := by decide +kernel

private def box12112_22_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram881_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram881_right : Option (Grid 12) := box12112_22_gram881_rightRows.map Grid.ofRows
private theorem box12112_22_gram881_right_eq : splitChild? row12112Orientation.signs box12112_22_gram881_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram881_right := by decide +kernel

private def box12112_22_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram881_left.bind (run row12112Orientation.signs 5 0xb063b36251207285b263))).map Grid.toRows)
private def box12112_22_gram882_run0 : Option (Grid 12) := box12112_22_gram882_run0Rows.map Grid.ofRows
private theorem box12112_22_gram882_run0_eq : (box12112_22_gram881_left.bind (run row12112Orientation.signs 5 0xb063b36251207285b263)) = box12112_22_gram882_run0 := by decide +kernel

private theorem box12112_22_gram882_run : box12112_22_gram881_left.bind (run row12112Orientation.signs 5 0xb063b36251207285b263) = box12112_22_gram882_run0 :=
  box12112_22_gram882_run0_eq

private def box12112_22_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram882_run0 0 0 2 3 (73670690216640) false).map Grid.toRows)
private def box12112_22_gram882_left : Option (Grid 12) := box12112_22_gram882_leftRows.map Grid.ofRows
private theorem box12112_22_gram882_left_eq : splitChild? row12112Orientation.signs box12112_22_gram882_run0 0 0 2 3 (73670690216640) false = box12112_22_gram882_left := by decide +kernel

private def box12112_22_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram882_run0 0 0 2 3 (73670690216640) true).map Grid.toRows)
private def box12112_22_gram882_right : Option (Grid 12) := box12112_22_gram882_rightRows.map Grid.ofRows
private theorem box12112_22_gram882_right_eq : splitChild? row12112Orientation.signs box12112_22_gram882_run0 0 0 2 3 (73670690216640) true = box12112_22_gram882_right := by decide +kernel

private def box12112_22_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram882_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130))).map Grid.toRows)
private def box12112_22_gram883_run0 : Option (Grid 12) := box12112_22_gram883_run0Rows.map Grid.ofRows
private theorem box12112_22_gram883_run0_eq : (box12112_22_gram882_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130)) = box12112_22_gram883_run0 := by decide +kernel

private theorem box12112_22_gram883_run : box12112_22_gram882_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130) = box12112_22_gram883_run0 :=
  box12112_22_gram883_run0_eq

def box12112_22_gram883 : Tree 12 := .close 7 0x2183816281528632613251322130
private theorem box12112_22_gram883_checked : box12112_22_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram882_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram883_run (by decide +kernel)

private def box12112_22_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram882_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b362936292717521b3877285b8737563b26372634253b36291626132513292712130b120))).map Grid.toRows)
private def box12112_22_gram884_run0 : Option (Grid 12) := box12112_22_gram884_run0Rows.map Grid.ofRows
private theorem box12112_22_gram884_run0_eq : (box12112_22_gram882_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b362936292717521b3877285b8737563b26372634253b36291626132513292712130b120)) = box12112_22_gram884_run0 := by decide +kernel

private def box12112_22_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram884_run0.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362b263b372b362))).map Grid.toRows)
private def box12112_22_gram884_run32 : Option (Grid 12) := box12112_22_gram884_run32Rows.map Grid.ofRows
private theorem box12112_22_gram884_run32_eq : (box12112_22_gram884_run0.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b362b263b372b362)) = box12112_22_gram884_run32 := by decide +kernel

private theorem box12112_22_gram884_run : box12112_22_gram882_right.bind (run row12112Orientation.signs 41 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b362936292717521b3877285b8737563b26372634253b36291626132513292712130b120) = box12112_22_gram884_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b362936292717521b3877285b8737563b26372634253b36291626132513292712130b120 box12112_22_gram884_run0_eq (box12112_22_gram884_run32_eq)

private def box12112_22_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram884_run32 0 0 3 6 (101378774236981) false).map Grid.toRows)
private def box12112_22_gram884_left : Option (Grid 12) := box12112_22_gram884_leftRows.map Grid.ofRows
private theorem box12112_22_gram884_left_eq : splitChild? row12112Orientation.signs box12112_22_gram884_run32 0 0 3 6 (101378774236981) false = box12112_22_gram884_left := by decide +kernel

private def box12112_22_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram884_run32 0 0 3 6 (101378774236981) true).map Grid.toRows)
private def box12112_22_gram884_right : Option (Grid 12) := box12112_22_gram884_rightRows.map Grid.ofRows
private theorem box12112_22_gram884_right_eq : splitChild? row12112Orientation.signs box12112_22_gram884_run32 0 0 3 6 (101378774236981) true = box12112_22_gram884_right := by decide +kernel

private def box12112_22_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram884_left.bind (run row12112Orientation.signs 32 0xb172b142b432b241b42143214296b172b432b132645142514321421054bab263b372b362b432403143214210b563b263b3724031432172857563b2637263b37243917683b26372639362916265326132))).map Grid.toRows)
private def box12112_22_gram885_run0 : Option (Grid 12) := box12112_22_gram885_run0Rows.map Grid.ofRows
private theorem box12112_22_gram885_run0_eq : (box12112_22_gram884_left.bind (run row12112Orientation.signs 32 0xb172b142b432b241b42143214296b172b432b132645142514321421054bab263b372b362b432403143214210b563b263b3724031432172857563b2637263b37243917683b26372639362916265326132)) = box12112_22_gram885_run0 := by decide +kernel

private def box12112_22_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram885_run0.bind (run row12112Orientation.signs 8 0xb172b142b432b241b42143214296b172))).map Grid.toRows)
private def box12112_22_gram885_run32 : Option (Grid 12) := box12112_22_gram885_run32Rows.map Grid.ofRows
private theorem box12112_22_gram885_run32_eq : (box12112_22_gram885_run0.bind (run row12112Orientation.signs 8 0xb172b142b432b241b42143214296b172)) = box12112_22_gram885_run32 := by decide +kernel

private theorem box12112_22_gram885_run : box12112_22_gram884_left.bind (run row12112Orientation.signs 40 0xb172b142b432b241b42143214296b172b432b132645142514321421054bab263b372b362b432403143214210b563b263b3724031432172857563b2637263b37243917683b26372639362916265326132) = box12112_22_gram885_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb172b142b432b241b42143214296b172b432b132645142514321421054bab263b372b362b432403143214210b563b263b3724031432172857563b2637263b37243917683b26372639362916265326132 box12112_22_gram885_run0_eq (box12112_22_gram885_run32_eq)

def box12112_22_gram885 : Tree 12 := .close 40 0xb172b142b432b241b42143214296b172b432b132645142514321421054bab263b372b362b432403143214210b563b263b3724031432172857563b2637263b37243917683b26372639362916265326132
private theorem box12112_22_gram885_checked : box12112_22_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram884_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram885_run (by decide +kernel)

private def box12112_22_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram884_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372b172b362b132645140314321421054bab873b563b263b372b362b43240314321b2637263b372b3624391728576837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_22_gram886_run0 : Option (Grid 12) := box12112_22_gram886_run0Rows.map Grid.ofRows
private theorem box12112_22_gram886_run0_eq : (box12112_22_gram884_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372b172b362b132645140314321421054bab873b563b263b372b362b43240314321b2637263b372b3624391728576837563b2637263b372b3629362916265326132)) = box12112_22_gram886_run0 := by decide +kernel

private def box12112_22_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram886_run0.bind (run row12112Orientation.signs 25 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372))).map Grid.toRows)
private def box12112_22_gram886_run32 : Option (Grid 12) := box12112_22_gram886_run32Rows.map Grid.ofRows
private theorem box12112_22_gram886_run32_eq : (box12112_22_gram886_run0.bind (run row12112Orientation.signs 25 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372)) = box12112_22_gram886_run32 := by decide +kernel

private theorem box12112_22_gram886_run : box12112_22_gram884_right.bind (run row12112Orientation.signs 57 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372b172b362b132645140314321421054bab873b563b263b372b362b43240314321b2637263b372b3624391728576837563b2637263b372b3629362916265326132) = box12112_22_gram886_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372b172b362b132645140314321421054bab873b563b263b372b362b43240314321b2637263b372b3624391728576837563b2637263b372b3629362916265326132 box12112_22_gram886_run0_eq (box12112_22_gram886_run32_eq)

def box12112_22_gram886 : Tree 12 := .close 57 0x21b7b1a4a194a954b2639582b372b362a14242b192714251b421421054baa2b84296a8b572b3b873b563b263b453b582b372b172b362b132645140314321421054bab873b563b263b372b362b43240314321b2637263b372b3624391728576837563b2637263b372b3629362916265326132
private theorem box12112_22_gram886_checked : box12112_22_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram884_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram886_run (by decide +kernel)

def box12112_22_gram884 : Tree 12 := .split 41 0xb263b372b362b263b372b362b263b372b362b263b372b3624210b263b372b3624031b263b372b36243917285b263b362936292717521b3877285b8737563b26372634253b36291626132513292712130b120 3 6 (101378774236981) box12112_22_gram885 box12112_22_gram886
private theorem box12112_22_gram884_checked : box12112_22_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram882_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram884_run box12112_22_gram884_left_eq box12112_22_gram884_right_eq box12112_22_gram885_checked box12112_22_gram886_checked

def box12112_22_gram882 : Tree 12 := .split 5 0xb063b36251207285b263 2 3 (73670690216640) box12112_22_gram883 box12112_22_gram884
private theorem box12112_22_gram882_checked : box12112_22_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram881_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram882_run box12112_22_gram882_left_eq box12112_22_gram882_right_eq box12112_22_gram883_checked box12112_22_gram884_checked

private def box12112_22_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram881_right.bind (run row12112Orientation.signs 6 0x328032606082806286328620))).map Grid.toRows)
private def box12112_22_gram887_run0 : Option (Grid 12) := box12112_22_gram887_run0Rows.map Grid.ofRows
private theorem box12112_22_gram887_run0_eq : (box12112_22_gram881_right.bind (run row12112Orientation.signs 6 0x328032606082806286328620)) = box12112_22_gram887_run0 := by decide +kernel

private theorem box12112_22_gram887_run : box12112_22_gram881_right.bind (run row12112Orientation.signs 6 0x328032606082806286328620) = box12112_22_gram887_run0 :=
  box12112_22_gram887_run0_eq

def box12112_22_gram887 : Tree 12 := .close 6 0x328032606082806286328620
private theorem box12112_22_gram887_checked : box12112_22_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram881_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram887_run (by decide +kernel)

def box12112_22_gram881 : Tree 12 := .split 6 0x726376835063865265326032 2 8 (-93948630028777) box12112_22_gram882 box12112_22_gram887
private theorem box12112_22_gram881_checked : box12112_22_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram865_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram881_run box12112_22_gram881_left_eq box12112_22_gram881_right_eq box12112_22_gram882_checked box12112_22_gram887_checked

def box12112_22_gram865 : Tree 12 := .split 0 0x0 3 6 (89527927366841) box12112_22_gram866 box12112_22_gram881
private theorem box12112_22_gram865_checked : box12112_22_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram861_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram865_run box12112_22_gram865_left_eq box12112_22_gram865_right_eq box12112_22_gram866_checked box12112_22_gram881_checked

def box12112_22_gram861 : Tree 12 := .split 1 0x6582 2 3 (57612450279459) box12112_22_gram862 box12112_22_gram865
private theorem box12112_22_gram861_checked : box12112_22_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram860_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram861_run box12112_22_gram861_left_eq box12112_22_gram861_right_eq box12112_22_gram862_checked box12112_22_gram865_checked

private theorem box12112_22_gram888_run : box12112_22_gram860_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram860_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram860_right

private def box12112_22_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram860_right 0 0 2 3 (57612450279459) false).map Grid.toRows)
private def box12112_22_gram888_left : Option (Grid 12) := box12112_22_gram888_leftRows.map Grid.ofRows
private theorem box12112_22_gram888_left_eq : splitChild? row12112Orientation.signs box12112_22_gram860_right 0 0 2 3 (57612450279459) false = box12112_22_gram888_left := by decide +kernel

private def box12112_22_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram860_right 0 0 2 3 (57612450279459) true).map Grid.toRows)
private def box12112_22_gram888_right : Option (Grid 12) := box12112_22_gram888_rightRows.map Grid.ofRows
private theorem box12112_22_gram888_right_eq : splitChild? row12112Orientation.signs box12112_22_gram860_right 0 0 2 3 (57612450279459) true = box12112_22_gram888_right := by decide +kernel

private def box12112_22_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram888_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032))).map Grid.toRows)
private def box12112_22_gram889_run0 : Option (Grid 12) := box12112_22_gram889_run0Rows.map Grid.ofRows
private theorem box12112_22_gram889_run0_eq : (box12112_22_gram888_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032)) = box12112_22_gram889_run0 := by decide +kernel

private theorem box12112_22_gram889_run : box12112_22_gram888_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032) = box12112_22_gram889_run0 :=
  box12112_22_gram889_run0_eq

def box12112_22_gram889 : Tree 12 := .close 8 0x60526532658250628620658260826032
private theorem box12112_22_gram889_checked : box12112_22_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram888_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram889_run (by decide +kernel)

private def box12112_22_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram888_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_22_gram890_run0 : Option (Grid 12) := box12112_22_gram890_run0Rows.map Grid.ofRows
private theorem box12112_22_gram890_run0_eq : (box12112_22_gram888_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_22_gram890_run0 := by decide +kernel

private theorem box12112_22_gram890_run : box12112_22_gram888_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_22_gram890_run0 :=
  box12112_22_gram890_run0_eq

def box12112_22_gram890 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_22_gram890_checked : box12112_22_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram888_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram890_run (by decide +kernel)

def box12112_22_gram888 : Tree 12 := .split 0 0x0 2 3 (57612450279459) box12112_22_gram889 box12112_22_gram890
private theorem box12112_22_gram888_checked : box12112_22_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram860_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram888_run box12112_22_gram888_left_eq box12112_22_gram888_right_eq box12112_22_gram889_checked box12112_22_gram890_checked

def box12112_22_gram860 : Tree 12 := .split 2 0x61308673 2 8 (-71131076820884) box12112_22_gram861 box12112_22_gram888
theorem box12112_22_gram860_checked : box12112_22_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram800_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram860_run box12112_22_gram860_left_eq box12112_22_gram860_right_eq box12112_22_gram861_checked box12112_22_gram888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

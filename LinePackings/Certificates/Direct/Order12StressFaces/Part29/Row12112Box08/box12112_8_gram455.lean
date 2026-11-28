module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_8_gram455_run : box12112_8_gram323_right.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram323_right :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram323_right

private def box12112_8_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram323_right 0 0 2 3 (84031411863967) false).map Grid.toRows)
private def box12112_8_gram455_left : Option (Grid 12) := box12112_8_gram455_leftRows.map Grid.ofRows
private theorem box12112_8_gram455_left_eq : splitChild? row12112Orientation.signs box12112_8_gram323_right 0 0 2 3 (84031411863967) false = box12112_8_gram455_left := by decide +kernel

private def box12112_8_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram323_right 0 0 2 3 (84031411863967) true).map Grid.toRows)
private def box12112_8_gram455_right : Option (Grid 12) := box12112_8_gram455_rightRows.map Grid.ofRows
private theorem box12112_8_gram455_right_eq : splitChild? row12112Orientation.signs box12112_8_gram323_right 0 0 2 3 (84031411863967) true = box12112_8_gram455_right := by decide +kernel

private theorem box12112_8_gram456_run : box12112_8_gram455_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram455_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram455_left

private def box12112_8_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram455_left 0 0 3 6 (60859746385644) false).map Grid.toRows)
private def box12112_8_gram456_left : Option (Grid 12) := box12112_8_gram456_leftRows.map Grid.ofRows
private theorem box12112_8_gram456_left_eq : splitChild? row12112Orientation.signs box12112_8_gram455_left 0 0 3 6 (60859746385644) false = box12112_8_gram456_left := by decide +kernel

private def box12112_8_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram455_left 0 0 3 6 (60859746385644) true).map Grid.toRows)
private def box12112_8_gram456_right : Option (Grid 12) := box12112_8_gram456_rightRows.map Grid.ofRows
private theorem box12112_8_gram456_right_eq : splitChild? row12112Orientation.signs box12112_8_gram455_left 0 0 3 6 (60859746385644) true = box12112_8_gram456_right := by decide +kernel

private def box12112_8_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram456_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_8_gram457_run0 : Option (Grid 12) := box12112_8_gram457_run0Rows.map Grid.ofRows
private theorem box12112_8_gram457_run0_eq : (box12112_8_gram456_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_8_gram457_run0 := by decide +kernel

private theorem box12112_8_gram457_run : box12112_8_gram456_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_8_gram457_run0 :=
  box12112_8_gram457_run0_eq

private def box12112_8_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram457_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram457_left : Option (Grid 12) := box12112_8_gram457_leftRows.map Grid.ofRows
private theorem box12112_8_gram457_left_eq : splitChild? row12112Orientation.signs box12112_8_gram457_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram457_left := by decide +kernel

private def box12112_8_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram457_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram457_right : Option (Grid 12) := box12112_8_gram457_rightRows.map Grid.ofRows
private theorem box12112_8_gram457_right_eq : splitChild? row12112Orientation.signs box12112_8_gram457_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram457_right := by decide +kernel

private theorem box12112_8_gram458_run : box12112_8_gram457_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram457_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram457_left

private def box12112_8_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram457_left 0 0 2 3 (50968175895938) false).map Grid.toRows)
private def box12112_8_gram458_left : Option (Grid 12) := box12112_8_gram458_leftRows.map Grid.ofRows
private theorem box12112_8_gram458_left_eq : splitChild? row12112Orientation.signs box12112_8_gram457_left 0 0 2 3 (50968175895938) false = box12112_8_gram458_left := by decide +kernel

private def box12112_8_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram457_left 0 0 2 3 (50968175895938) true).map Grid.toRows)
private def box12112_8_gram458_right : Option (Grid 12) := box12112_8_gram458_rightRows.map Grid.ofRows
private theorem box12112_8_gram458_right_eq : splitChild? row12112Orientation.signs box12112_8_gram457_left 0 0 2 3 (50968175895938) true = box12112_8_gram458_right := by decide +kernel

private def box12112_8_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram458_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532))).map Grid.toRows)
private def box12112_8_gram459_run0 : Option (Grid 12) := box12112_8_gram459_run0Rows.map Grid.ofRows
private theorem box12112_8_gram459_run0_eq : (box12112_8_gram458_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532)) = box12112_8_gram459_run0 := by decide +kernel

private theorem box12112_8_gram459_run : box12112_8_gram458_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532) = box12112_8_gram459_run0 :=
  box12112_8_gram459_run0_eq

def box12112_8_gram459 : Tree 12 := .close 6 0x63b776836382863286526532
private theorem box12112_8_gram459_checked : box12112_8_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram459_run (by decide +kernel)

private def box12112_8_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram458_right.bind (run row12112Orientation.signs 4 0x5120506360322130))).map Grid.toRows)
private def box12112_8_gram460_run0 : Option (Grid 12) := box12112_8_gram460_run0Rows.map Grid.ofRows
private theorem box12112_8_gram460_run0_eq : (box12112_8_gram458_right.bind (run row12112Orientation.signs 4 0x5120506360322130)) = box12112_8_gram460_run0 := by decide +kernel

private theorem box12112_8_gram460_run : box12112_8_gram458_right.bind (run row12112Orientation.signs 4 0x5120506360322130) = box12112_8_gram460_run0 :=
  box12112_8_gram460_run0_eq

private def box12112_8_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram460_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram460_left : Option (Grid 12) := box12112_8_gram460_leftRows.map Grid.ofRows
private theorem box12112_8_gram460_left_eq : splitChild? row12112Orientation.signs box12112_8_gram460_run0 0 0 3 6 (36761313329966) false = box12112_8_gram460_left := by decide +kernel

private def box12112_8_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram460_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram460_right : Option (Grid 12) := box12112_8_gram460_rightRows.map Grid.ofRows
private theorem box12112_8_gram460_right_eq : splitChild? row12112Orientation.signs box12112_8_gram460_run0 0 0 3 6 (36761313329966) true = box12112_8_gram460_right := by decide +kernel

private theorem box12112_8_gram461_run : box12112_8_gram460_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram460_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram460_left

private def box12112_8_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram460_left 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram461_left : Option (Grid 12) := box12112_8_gram461_leftRows.map Grid.ofRows
private theorem box12112_8_gram461_left_eq : splitChild? row12112Orientation.signs box12112_8_gram460_left 0 0 2 8 (-88234466724836) false = box12112_8_gram461_left := by decide +kernel

private def box12112_8_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram460_left 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram461_right : Option (Grid 12) := box12112_8_gram461_rightRows.map Grid.ofRows
private theorem box12112_8_gram461_right_eq : splitChild? row12112Orientation.signs box12112_8_gram460_left 0 0 2 8 (-88234466724836) true = box12112_8_gram461_right := by decide +kernel

private theorem box12112_8_gram462_run : box12112_8_gram461_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram461_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram461_left

private def box12112_8_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram461_left 0 0 2 3 (67499793879952) false).map Grid.toRows)
private def box12112_8_gram462_left : Option (Grid 12) := box12112_8_gram462_leftRows.map Grid.ofRows
private theorem box12112_8_gram462_left_eq : splitChild? row12112Orientation.signs box12112_8_gram461_left 0 0 2 3 (67499793879952) false = box12112_8_gram462_left := by decide +kernel

private def box12112_8_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram461_left 0 0 2 3 (67499793879952) true).map Grid.toRows)
private def box12112_8_gram462_right : Option (Grid 12) := box12112_8_gram462_rightRows.map Grid.ofRows
private theorem box12112_8_gram462_right_eq : splitChild? row12112Orientation.signs box12112_8_gram461_left 0 0 2 3 (67499793879952) true = box12112_8_gram462_right := by decide +kernel

private def box12112_8_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram462_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130))).map Grid.toRows)
private def box12112_8_gram463_run0 : Option (Grid 12) := box12112_8_gram463_run0Rows.map Grid.ofRows
private theorem box12112_8_gram463_run0_eq : (box12112_8_gram462_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130)) = box12112_8_gram463_run0 := by decide +kernel

private theorem box12112_8_gram463_run : box12112_8_gram462_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130) = box12112_8_gram463_run0 :=
  box12112_8_gram463_run0_eq

def box12112_8_gram463 : Tree 12 := .close 9 0x819484619182863286526532813261322130
private theorem box12112_8_gram463_checked : box12112_8_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram463_run (by decide +kernel)

private def box12112_8_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram462_right.bind (run row12112Orientation.signs 16 0xb263b3727283b263b37272819182813292717283b263b1628152613251322130))).map Grid.toRows)
private def box12112_8_gram464_run0 : Option (Grid 12) := box12112_8_gram464_run0Rows.map Grid.ofRows
private theorem box12112_8_gram464_run0_eq : (box12112_8_gram462_right.bind (run row12112Orientation.signs 16 0xb263b3727283b263b37272819182813292717283b263b1628152613251322130)) = box12112_8_gram464_run0 := by decide +kernel

private theorem box12112_8_gram464_run : box12112_8_gram462_right.bind (run row12112Orientation.signs 16 0xb263b3727283b263b37272819182813292717283b263b1628152613251322130) = box12112_8_gram464_run0 :=
  box12112_8_gram464_run0_eq

private def box12112_8_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram464_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram464_left : Option (Grid 12) := box12112_8_gram464_leftRows.map Grid.ofRows
private theorem box12112_8_gram464_left_eq : splitChild? row12112Orientation.signs box12112_8_gram464_run0 0 0 3 6 (24712096802127) false = box12112_8_gram464_left := by decide +kernel

private def box12112_8_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram464_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram464_right : Option (Grid 12) := box12112_8_gram464_rightRows.map Grid.ofRows
private theorem box12112_8_gram464_right_eq : splitChild? row12112Orientation.signs box12112_8_gram464_run0 0 0 3 6 (24712096802127) true = box12112_8_gram464_right := by decide +kernel

private def box12112_8_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram464_left.bind (run row12112Orientation.signs 12 0x7263b37276b3b263b372b2637263653276b3b372b263b372))).map Grid.toRows)
private def box12112_8_gram465_run0 : Option (Grid 12) := box12112_8_gram465_run0Rows.map Grid.ofRows
private theorem box12112_8_gram465_run0_eq : (box12112_8_gram464_left.bind (run row12112Orientation.signs 12 0x7263b37276b3b263b372b2637263653276b3b372b263b372)) = box12112_8_gram465_run0 := by decide +kernel

private theorem box12112_8_gram465_run : box12112_8_gram464_left.bind (run row12112Orientation.signs 12 0x7263b37276b3b263b372b2637263653276b3b372b263b372) = box12112_8_gram465_run0 :=
  box12112_8_gram465_run0_eq

private def box12112_8_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram465_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram465_left : Option (Grid 12) := box12112_8_gram465_leftRows.map Grid.ofRows
private theorem box12112_8_gram465_left_eq : splitChild? row12112Orientation.signs box12112_8_gram465_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram465_left := by decide +kernel

private def box12112_8_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram465_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram465_right : Option (Grid 12) := box12112_8_gram465_rightRows.map Grid.ofRows
private theorem box12112_8_gram465_right_eq : splitChild? row12112Orientation.signs box12112_8_gram465_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram465_right := by decide +kernel

private def box12112_8_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram465_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132))).map Grid.toRows)
private def box12112_8_gram466_run0 : Option (Grid 12) := box12112_8_gram466_run0Rows.map Grid.ofRows
private theorem box12112_8_gram466_run0_eq : (box12112_8_gram465_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132)) = box12112_8_gram466_run0 := by decide +kernel

private theorem box12112_8_gram466_run : box12112_8_gram465_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132) = box12112_8_gram466_run0 :=
  box12112_8_gram466_run0_eq

def box12112_8_gram466 : Tree 12 := .close 9 0xb1a5a194b563538291825182b372b1328132
private theorem box12112_8_gram466_checked : box12112_8_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram465_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram466_run (by decide +kernel)

private def box12112_8_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram465_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132))).map Grid.toRows)
private def box12112_8_gram467_run0 : Option (Grid 12) := box12112_8_gram467_run0Rows.map Grid.ofRows
private theorem box12112_8_gram467_run0_eq : (box12112_8_gram465_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132)) = box12112_8_gram467_run0 := by decide +kernel

private theorem box12112_8_gram467_run : box12112_8_gram465_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132) = box12112_8_gram467_run0 :=
  box12112_8_gram467_run0_eq

def box12112_8_gram467 : Tree 12 := .close 7 0xb1a5a194b56391825182b1328132
private theorem box12112_8_gram467_checked : box12112_8_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram467_run (by decide +kernel)

def box12112_8_gram465 : Tree 12 := .split 12 0x7263b37276b3b263b372b2637263653276b3b372b263b372 2 8 (-99956054524324) box12112_8_gram466 box12112_8_gram467
private theorem box12112_8_gram465_checked : box12112_8_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram464_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram465_run box12112_8_gram465_left_eq box12112_8_gram465_right_eq box12112_8_gram466_checked box12112_8_gram467_checked

private def box12112_8_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram464_right.bind (run row12112Orientation.signs 32 0x51a4a1949182a1528152a2b1546151bab1a5b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b2637263b3726532538676b3b2637263b3728632a19476b38673b263b3729162763265326132))).map Grid.toRows)
private def box12112_8_gram468_run0 : Option (Grid 12) := box12112_8_gram468_run0Rows.map Grid.ofRows
private theorem box12112_8_gram468_run0_eq : (box12112_8_gram464_right.bind (run row12112Orientation.signs 32 0x51a4a1949182a1528152a2b1546151bab1a5b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b2637263b3726532538676b3b2637263b3728632a19476b38673b263b3729162763265326132)) = box12112_8_gram468_run0 := by decide +kernel

private def box12112_8_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram468_run0.bind (run row12112Orientation.signs 10 0x51a4a1949182a1528152a2b1546151bab1a5b563))).map Grid.toRows)
private def box12112_8_gram468_run32 : Option (Grid 12) := box12112_8_gram468_run32Rows.map Grid.ofRows
private theorem box12112_8_gram468_run32_eq : (box12112_8_gram468_run0.bind (run row12112Orientation.signs 10 0x51a4a1949182a1528152a2b1546151bab1a5b563)) = box12112_8_gram468_run32 := by decide +kernel

private theorem box12112_8_gram468_run : box12112_8_gram464_right.bind (run row12112Orientation.signs 42 0x51a4a1949182a1528152a2b1546151bab1a5b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b2637263b3726532538676b3b2637263b3728632a19476b38673b263b3729162763265326132) = box12112_8_gram468_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51a4a1949182a1528152a2b1546151bab1a5b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b2637263b3726532538676b3b2637263b3728632a19476b38673b263b3729162763265326132 box12112_8_gram468_run0_eq (box12112_8_gram468_run32_eq)

def box12112_8_gram468 : Tree 12 := .close 42 0x51a4a1949182a1528152a2b1546151bab1a5b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b2637263b3726532538676b3b2637263b3728632a19476b38673b263b3729162763265326132
private theorem box12112_8_gram468_checked : box12112_8_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram468_run (by decide +kernel)

def box12112_8_gram464 : Tree 12 := .split 16 0xb263b3727283b263b37272819182813292717283b263b1628152613251322130 3 6 (24712096802127) box12112_8_gram465 box12112_8_gram468
private theorem box12112_8_gram464_checked : box12112_8_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram464_run box12112_8_gram464_left_eq box12112_8_gram464_right_eq box12112_8_gram465_checked box12112_8_gram468_checked

def box12112_8_gram462 : Tree 12 := .split 0 0x0 2 3 (67499793879952) box12112_8_gram463 box12112_8_gram464
private theorem box12112_8_gram462_checked : box12112_8_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram462_run box12112_8_gram462_left_eq box12112_8_gram462_right_eq box12112_8_gram463_checked box12112_8_gram464_checked

private def box12112_8_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram461_right.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632618386528132))).map Grid.toRows)
private def box12112_8_gram469_run0 : Option (Grid 12) := box12112_8_gram469_run0Rows.map Grid.ofRows
private theorem box12112_8_gram469_run0_eq : (box12112_8_gram461_right.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632618386528132)) = box12112_8_gram469_run0 := by decide +kernel

private theorem box12112_8_gram469_run : box12112_8_gram461_right.bind (run row12112Orientation.signs 10 0x8194918284618263816361828632618386528132) = box12112_8_gram469_run0 :=
  box12112_8_gram469_run0_eq

def box12112_8_gram469 : Tree 12 := .close 10 0x8194918284618263816361828632618386528132
private theorem box12112_8_gram469_checked : box12112_8_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram469_run (by decide +kernel)

def box12112_8_gram461 : Tree 12 := .split 0 0x0 2 8 (-88234466724836) box12112_8_gram462 box12112_8_gram469
private theorem box12112_8_gram461_checked : box12112_8_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram461_run box12112_8_gram461_left_eq box12112_8_gram461_right_eq box12112_8_gram462_checked box12112_8_gram469_checked

private def box12112_8_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram460_right.bind (run row12112Orientation.signs 2 0x72636532))).map Grid.toRows)
private def box12112_8_gram470_run0 : Option (Grid 12) := box12112_8_gram470_run0Rows.map Grid.ofRows
private theorem box12112_8_gram470_run0_eq : (box12112_8_gram460_right.bind (run row12112Orientation.signs 2 0x72636532)) = box12112_8_gram470_run0 := by decide +kernel

private theorem box12112_8_gram470_run : box12112_8_gram460_right.bind (run row12112Orientation.signs 2 0x72636532) = box12112_8_gram470_run0 :=
  box12112_8_gram470_run0_eq

private def box12112_8_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram470_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram470_left : Option (Grid 12) := box12112_8_gram470_leftRows.map Grid.ofRows
private theorem box12112_8_gram470_left_eq : splitChild? row12112Orientation.signs box12112_8_gram470_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram470_left := by decide +kernel

private def box12112_8_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram470_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram470_right : Option (Grid 12) := box12112_8_gram470_rightRows.map Grid.ofRows
private theorem box12112_8_gram470_right_eq : splitChild? row12112Orientation.signs box12112_8_gram470_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram470_right := by decide +kernel

private theorem box12112_8_gram471_run : box12112_8_gram470_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram470_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram470_left

private def box12112_8_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram470_left 0 0 2 3 (67499793879952) false).map Grid.toRows)
private def box12112_8_gram471_left : Option (Grid 12) := box12112_8_gram471_leftRows.map Grid.ofRows
private theorem box12112_8_gram471_left_eq : splitChild? row12112Orientation.signs box12112_8_gram470_left 0 0 2 3 (67499793879952) false = box12112_8_gram471_left := by decide +kernel

private def box12112_8_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram470_left 0 0 2 3 (67499793879952) true).map Grid.toRows)
private def box12112_8_gram471_right : Option (Grid 12) := box12112_8_gram471_rightRows.map Grid.ofRows
private theorem box12112_8_gram471_right_eq : splitChild? row12112Orientation.signs box12112_8_gram470_left 0 0 2 3 (67499793879952) true = box12112_8_gram471_right := by decide +kernel

private def box12112_8_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram471_left.bind (run row12112Orientation.signs 10 0x8194846186218163918261828652813261322130))).map Grid.toRows)
private def box12112_8_gram472_run0 : Option (Grid 12) := box12112_8_gram472_run0Rows.map Grid.ofRows
private theorem box12112_8_gram472_run0_eq : (box12112_8_gram471_left.bind (run row12112Orientation.signs 10 0x8194846186218163918261828652813261322130)) = box12112_8_gram472_run0 := by decide +kernel

private theorem box12112_8_gram472_run : box12112_8_gram471_left.bind (run row12112Orientation.signs 10 0x8194846186218163918261828652813261322130) = box12112_8_gram472_run0 :=
  box12112_8_gram472_run0_eq

def box12112_8_gram472 : Tree 12 := .close 10 0x8194846186218163918261828652813261322130
private theorem box12112_8_gram472_checked : box12112_8_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram471_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram472_run (by decide +kernel)

private def box12112_8_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram471_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372a152a2b1b1a5b563b263b372b1726532713253867283b263b372863272818621a19451829162813292717283b26391639362b162865281526132513292712130))).map Grid.toRows)
private def box12112_8_gram473_run0 : Option (Grid 12) := box12112_8_gram473_run0Rows.map Grid.ofRows
private theorem box12112_8_gram473_run0_eq : (box12112_8_gram471_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372a152a2b1b1a5b563b263b372b1726532713253867283b263b372863272818621a19451829162813292717283b26391639362b162865281526132513292712130)) = box12112_8_gram473_run0 := by decide +kernel

private def box12112_8_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram473_run0.bind (run row12112Orientation.signs 23 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372))).map Grid.toRows)
private def box12112_8_gram473_run32 : Option (Grid 12) := box12112_8_gram473_run32Rows.map Grid.ofRows
private theorem box12112_8_gram473_run32_eq : (box12112_8_gram473_run0.bind (run row12112Orientation.signs 23 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372)) = box12112_8_gram473_run32 := by decide +kernel

private theorem box12112_8_gram473_run : box12112_8_gram471_right.bind (run row12112Orientation.signs 55 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372a152a2b1b1a5b563b263b372b1726532713253867283b263b372863272818621a19451829162813292717283b26391639362b162865281526132513292712130) = box12112_8_gram473_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372a152a2b1b1a5b563b263b372b1726532713253867283b263b372863272818621a19451829162813292717283b26391639362b162865281526132513292712130 box12112_8_gram473_run0_eq (box12112_8_gram473_run32_eq)

def box12112_8_gram473 : Tree 12 := .close 55 0xb1a2a152b132a2b1a25151bab387b1a5b873b563b263b372a1526532b132a2b1b82151ba5386b1a5b563b263b372a152a2b1b1a5b563b263b372b1726532713253867283b263b372863272818621a19451829162813292717283b26391639362b162865281526132513292712130
private theorem box12112_8_gram473_checked : box12112_8_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram471_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram473_run (by decide +kernel)

def box12112_8_gram471 : Tree 12 := .split 0 0x0 2 3 (67499793879952) box12112_8_gram472 box12112_8_gram473
private theorem box12112_8_gram471_checked : box12112_8_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram471_run box12112_8_gram471_left_eq box12112_8_gram471_right_eq box12112_8_gram472_checked box12112_8_gram473_checked

private def box12112_8_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram470_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_8_gram474_run0 : Option (Grid 12) := box12112_8_gram474_run0Rows.map Grid.ofRows
private theorem box12112_8_gram474_run0_eq : (box12112_8_gram470_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_8_gram474_run0 := by decide +kernel

private theorem box12112_8_gram474_run : box12112_8_gram470_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_8_gram474_run0 :=
  box12112_8_gram474_run0_eq

def box12112_8_gram474 : Tree 12 := .close 2 0x86528632
private theorem box12112_8_gram474_checked : box12112_8_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram470_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram474_run (by decide +kernel)

def box12112_8_gram470 : Tree 12 := .split 2 0x72636532 2 8 (-88234466724836) box12112_8_gram471 box12112_8_gram474
private theorem box12112_8_gram470_checked : box12112_8_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram460_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram470_run box12112_8_gram470_left_eq box12112_8_gram470_right_eq box12112_8_gram471_checked box12112_8_gram474_checked

def box12112_8_gram460 : Tree 12 := .split 4 0x5120506360322130 3 6 (36761313329966) box12112_8_gram461 box12112_8_gram470
private theorem box12112_8_gram460_checked : box12112_8_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram460_run box12112_8_gram460_left_eq box12112_8_gram460_right_eq box12112_8_gram461_checked box12112_8_gram470_checked

def box12112_8_gram458 : Tree 12 := .split 0 0x0 2 3 (50968175895938) box12112_8_gram459 box12112_8_gram460
private theorem box12112_8_gram458_checked : box12112_8_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram458_run box12112_8_gram458_left_eq box12112_8_gram458_right_eq box12112_8_gram459_checked box12112_8_gram460_checked

private def box12112_8_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram457_right.bind (run row12112Orientation.signs 2 0x83628652))).map Grid.toRows)
private def box12112_8_gram475_run0 : Option (Grid 12) := box12112_8_gram475_run0Rows.map Grid.ofRows
private theorem box12112_8_gram475_run0_eq : (box12112_8_gram457_right.bind (run row12112Orientation.signs 2 0x83628652)) = box12112_8_gram475_run0 := by decide +kernel

private theorem box12112_8_gram475_run : box12112_8_gram457_right.bind (run row12112Orientation.signs 2 0x83628652) = box12112_8_gram475_run0 :=
  box12112_8_gram475_run0_eq

def box12112_8_gram475 : Tree 12 := .close 2 0x83628652
private theorem box12112_8_gram475_checked : box12112_8_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram475_run (by decide +kernel)

def box12112_8_gram457 : Tree 12 := .split 3 0x613065326032 2 8 (-64791291125861) box12112_8_gram458 box12112_8_gram475
private theorem box12112_8_gram457_checked : box12112_8_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram457_run box12112_8_gram457_left_eq box12112_8_gram457_right_eq box12112_8_gram458_checked box12112_8_gram475_checked

private def box12112_8_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram456_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_8_gram476_run0 : Option (Grid 12) := box12112_8_gram476_run0Rows.map Grid.ofRows
private theorem box12112_8_gram476_run0_eq : (box12112_8_gram456_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_8_gram476_run0 := by decide +kernel

private theorem box12112_8_gram476_run : box12112_8_gram456_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_8_gram476_run0 :=
  box12112_8_gram476_run0_eq

private def box12112_8_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram476_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram476_left : Option (Grid 12) := box12112_8_gram476_leftRows.map Grid.ofRows
private theorem box12112_8_gram476_left_eq : splitChild? row12112Orientation.signs box12112_8_gram476_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram476_left := by decide +kernel

private def box12112_8_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram476_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram476_right : Option (Grid 12) := box12112_8_gram476_rightRows.map Grid.ofRows
private theorem box12112_8_gram476_right_eq : splitChild? row12112Orientation.signs box12112_8_gram476_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram476_right := by decide +kernel

private def box12112_8_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram476_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_8_gram477_run0 : Option (Grid 12) := box12112_8_gram477_run0Rows.map Grid.ofRows
private theorem box12112_8_gram477_run0_eq : (box12112_8_gram476_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_8_gram477_run0 := by decide +kernel

private theorem box12112_8_gram477_run : box12112_8_gram476_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_8_gram477_run0 :=
  box12112_8_gram477_run0_eq

private def box12112_8_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram477_run0 0 0 2 3 (50968175895938) false).map Grid.toRows)
private def box12112_8_gram477_left : Option (Grid 12) := box12112_8_gram477_leftRows.map Grid.ofRows
private theorem box12112_8_gram477_left_eq : splitChild? row12112Orientation.signs box12112_8_gram477_run0 0 0 2 3 (50968175895938) false = box12112_8_gram477_left := by decide +kernel

private def box12112_8_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram477_run0 0 0 2 3 (50968175895938) true).map Grid.toRows)
private def box12112_8_gram477_right : Option (Grid 12) := box12112_8_gram477_rightRows.map Grid.ofRows
private theorem box12112_8_gram477_right_eq : splitChild? row12112Orientation.signs box12112_8_gram477_run0 0 0 2 3 (50968175895938) true = box12112_8_gram477_right := by decide +kernel

private def box12112_8_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram477_left.bind (run row12112Orientation.signs 11 0x60828632603232808620826580628652863265326032))).map Grid.toRows)
private def box12112_8_gram478_run0 : Option (Grid 12) := box12112_8_gram478_run0Rows.map Grid.ofRows
private theorem box12112_8_gram478_run0_eq : (box12112_8_gram477_left.bind (run row12112Orientation.signs 11 0x60828632603232808620826580628652863265326032)) = box12112_8_gram478_run0 := by decide +kernel

private theorem box12112_8_gram478_run : box12112_8_gram477_left.bind (run row12112Orientation.signs 11 0x60828632603232808620826580628652863265326032) = box12112_8_gram478_run0 :=
  box12112_8_gram478_run0_eq

def box12112_8_gram478 : Tree 12 := .close 11 0x60828632603232808620826580628652863265326032
private theorem box12112_8_gram478_checked : box12112_8_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram477_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram478_run (by decide +kernel)

private def box12112_8_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram477_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_8_gram479_run0 : Option (Grid 12) := box12112_8_gram479_run0Rows.map Grid.ofRows
private theorem box12112_8_gram479_run0_eq : (box12112_8_gram477_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_8_gram479_run0 := by decide +kernel

private theorem box12112_8_gram479_run : box12112_8_gram477_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_8_gram479_run0 :=
  box12112_8_gram479_run0_eq

private def box12112_8_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram479_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram479_left : Option (Grid 12) := box12112_8_gram479_leftRows.map Grid.ofRows
private theorem box12112_8_gram479_left_eq : splitChild? row12112Orientation.signs box12112_8_gram479_run0 0 0 3 6 (84958179441322) false = box12112_8_gram479_left := by decide +kernel

private def box12112_8_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram479_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram479_right : Option (Grid 12) := box12112_8_gram479_rightRows.map Grid.ofRows
private theorem box12112_8_gram479_right_eq : splitChild? row12112Orientation.signs box12112_8_gram479_run0 0 0 3 6 (84958179441322) true = box12112_8_gram479_right := by decide +kernel

private def box12112_8_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram479_left.bind (run row12112Orientation.signs 5 0x75637263768386526532))).map Grid.toRows)
private def box12112_8_gram480_run0 : Option (Grid 12) := box12112_8_gram480_run0Rows.map Grid.ofRows
private theorem box12112_8_gram480_run0_eq : (box12112_8_gram479_left.bind (run row12112Orientation.signs 5 0x75637263768386526532)) = box12112_8_gram480_run0 := by decide +kernel

private theorem box12112_8_gram480_run : box12112_8_gram479_left.bind (run row12112Orientation.signs 5 0x75637263768386526532) = box12112_8_gram480_run0 :=
  box12112_8_gram480_run0_eq

private def box12112_8_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram480_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram480_left : Option (Grid 12) := box12112_8_gram480_leftRows.map Grid.ofRows
private theorem box12112_8_gram480_left_eq : splitChild? row12112Orientation.signs box12112_8_gram480_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram480_left := by decide +kernel

private def box12112_8_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram480_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram480_right : Option (Grid 12) := box12112_8_gram480_rightRows.map Grid.ofRows
private theorem box12112_8_gram480_right_eq : splitChild? row12112Orientation.signs box12112_8_gram480_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram480_right := by decide +kernel

private def box12112_8_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram480_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_8_gram481_run0 : Option (Grid 12) := box12112_8_gram481_run0Rows.map Grid.ofRows
private theorem box12112_8_gram481_run0_eq : (box12112_8_gram480_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_8_gram481_run0 := by decide +kernel

private theorem box12112_8_gram481_run : box12112_8_gram480_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_8_gram481_run0 :=
  box12112_8_gram481_run0_eq

private def box12112_8_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram481_run0 0 0 2 3 (67499793879952) false).map Grid.toRows)
private def box12112_8_gram481_left : Option (Grid 12) := box12112_8_gram481_leftRows.map Grid.ofRows
private theorem box12112_8_gram481_left_eq : splitChild? row12112Orientation.signs box12112_8_gram481_run0 0 0 2 3 (67499793879952) false = box12112_8_gram481_left := by decide +kernel

private def box12112_8_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram481_run0 0 0 2 3 (67499793879952) true).map Grid.toRows)
private def box12112_8_gram481_right : Option (Grid 12) := box12112_8_gram481_rightRows.map Grid.ofRows
private theorem box12112_8_gram481_right_eq : splitChild? row12112Orientation.signs box12112_8_gram481_run0 0 0 2 3 (67499793879952) true = box12112_8_gram481_right := by decide +kernel

private def box12112_8_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram481_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_8_gram482_run0 : Option (Grid 12) := box12112_8_gram482_run0Rows.map Grid.ofRows
private theorem box12112_8_gram482_run0_eq : (box12112_8_gram481_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_8_gram482_run0 := by decide +kernel

private theorem box12112_8_gram482_run : box12112_8_gram481_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_8_gram482_run0 :=
  box12112_8_gram482_run0_eq

def box12112_8_gram482 : Tree 12 := .close 3 0x865286326532
private theorem box12112_8_gram482_checked : box12112_8_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram482_run (by decide +kernel)

private def box12112_8_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram481_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b2635182b37281327132a1947283b263b162916281526132513292712130))).map Grid.toRows)
private def box12112_8_gram483_run0 : Option (Grid 12) := box12112_8_gram483_run0Rows.map Grid.ofRows
private theorem box12112_8_gram483_run0_eq : (box12112_8_gram481_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b2635182b37281327132a1947283b263b162916281526132513292712130)) = box12112_8_gram483_run0 := by decide +kernel

private theorem box12112_8_gram483_run : box12112_8_gram481_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b2635182b37281327132a1947283b263b162916281526132513292712130) = box12112_8_gram483_run0 :=
  box12112_8_gram483_run0_eq

def box12112_8_gram483 : Tree 12 := .close 18 0x21b7b1a5b563b2635182b37281327132a1947283b263b162916281526132513292712130
private theorem box12112_8_gram483_checked : box12112_8_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram483_run (by decide +kernel)

def box12112_8_gram481 : Tree 12 := .split 1 0x7285 2 3 (67499793879952) box12112_8_gram482 box12112_8_gram483
private theorem box12112_8_gram481_checked : box12112_8_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram481_run box12112_8_gram481_left_eq box12112_8_gram481_right_eq box12112_8_gram482_checked box12112_8_gram483_checked

private def box12112_8_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram480_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_8_gram484_run0 : Option (Grid 12) := box12112_8_gram484_run0Rows.map Grid.ofRows
private theorem box12112_8_gram484_run0_eq : (box12112_8_gram480_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_8_gram484_run0 := by decide +kernel

private theorem box12112_8_gram484_run : box12112_8_gram480_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_8_gram484_run0 :=
  box12112_8_gram484_run0_eq

def box12112_8_gram484 : Tree 12 := .close 2 0x86328620
private theorem box12112_8_gram484_checked : box12112_8_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram480_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram484_run (by decide +kernel)

def box12112_8_gram480 : Tree 12 := .split 5 0x75637263768386526532 2 8 (-88234466724836) box12112_8_gram481 box12112_8_gram484
private theorem box12112_8_gram480_checked : box12112_8_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram480_run box12112_8_gram480_left_eq box12112_8_gram480_right_eq box12112_8_gram481_checked box12112_8_gram484_checked

private def box12112_8_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram479_right.bind (run row12112Orientation.signs 14 0xb263b387b873b3877285b87375637263b3627683b263865265326032))).map Grid.toRows)
private def box12112_8_gram485_run0 : Option (Grid 12) := box12112_8_gram485_run0Rows.map Grid.ofRows
private theorem box12112_8_gram485_run0_eq : (box12112_8_gram479_right.bind (run row12112Orientation.signs 14 0xb263b387b873b3877285b87375637263b3627683b263865265326032)) = box12112_8_gram485_run0 := by decide +kernel

private theorem box12112_8_gram485_run : box12112_8_gram479_right.bind (run row12112Orientation.signs 14 0xb263b387b873b3877285b87375637263b3627683b263865265326032) = box12112_8_gram485_run0 :=
  box12112_8_gram485_run0_eq

private def box12112_8_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram485_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram485_left : Option (Grid 12) := box12112_8_gram485_leftRows.map Grid.ofRows
private theorem box12112_8_gram485_left_eq : splitChild? row12112Orientation.signs box12112_8_gram485_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram485_left := by decide +kernel

private def box12112_8_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram485_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram485_right : Option (Grid 12) := box12112_8_gram485_rightRows.map Grid.ofRows
private theorem box12112_8_gram485_right_eq : splitChild? row12112Orientation.signs box12112_8_gram485_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram485_right := by decide +kernel

private def box12112_8_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram485_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b3727285b263b372b362))).map Grid.toRows)
private def box12112_8_gram486_run0 : Option (Grid 12) := box12112_8_gram486_run0Rows.map Grid.ofRows
private theorem box12112_8_gram486_run0_eq : (box12112_8_gram485_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b3727285b263b372b362)) = box12112_8_gram486_run0 := by decide +kernel

private theorem box12112_8_gram486_run : box12112_8_gram485_left.bind (run row12112Orientation.signs 11 0x32b6b273b372b3627283b263b3727285b263b372b362) = box12112_8_gram486_run0 :=
  box12112_8_gram486_run0_eq

def box12112_8_gram486 : Tree 12 := .close 11 0x32b6b273b372b3627283b263b3727285b263b372b362
private theorem box12112_8_gram486_checked : box12112_8_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram485_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram486_run (by decide +kernel)

private def box12112_8_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram485_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_8_gram487_run0 : Option (Grid 12) := box12112_8_gram487_run0Rows.map Grid.ofRows
private theorem box12112_8_gram487_run0_eq : (box12112_8_gram485_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_8_gram487_run0 := by decide +kernel

private theorem box12112_8_gram487_run : box12112_8_gram485_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_8_gram487_run0 :=
  box12112_8_gram487_run0_eq

def box12112_8_gram487 : Tree 12 := .close 2 0x86328620
private theorem box12112_8_gram487_checked : box12112_8_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram485_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram487_run (by decide +kernel)

def box12112_8_gram485 : Tree 12 := .split 14 0xb263b387b873b3877285b87375637263b3627683b263865265326032 2 8 (-88234466724836) box12112_8_gram486 box12112_8_gram487
private theorem box12112_8_gram485_checked : box12112_8_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram479_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram485_run box12112_8_gram485_left_eq box12112_8_gram485_right_eq box12112_8_gram486_checked box12112_8_gram487_checked

def box12112_8_gram479 : Tree 12 := .split 5 0x51626532613260322130 3 6 (84958179441322) box12112_8_gram480 box12112_8_gram485
private theorem box12112_8_gram479_checked : box12112_8_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram477_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram479_run box12112_8_gram479_left_eq box12112_8_gram479_right_eq box12112_8_gram480_checked box12112_8_gram485_checked

def box12112_8_gram477 : Tree 12 := .split 1 0x6582 2 3 (50968175895938) box12112_8_gram478 box12112_8_gram479
private theorem box12112_8_gram477_checked : box12112_8_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram477_run box12112_8_gram477_left_eq box12112_8_gram477_right_eq box12112_8_gram478_checked box12112_8_gram479_checked

private def box12112_8_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram476_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_8_gram488_run0 : Option (Grid 12) := box12112_8_gram488_run0Rows.map Grid.ofRows
private theorem box12112_8_gram488_run0_eq : (box12112_8_gram476_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_8_gram488_run0 := by decide +kernel

private theorem box12112_8_gram488_run : box12112_8_gram476_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_8_gram488_run0 :=
  box12112_8_gram488_run0_eq

private def box12112_8_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram488_run0 0 0 2 3 (50968175895938) false).map Grid.toRows)
private def box12112_8_gram488_left : Option (Grid 12) := box12112_8_gram488_leftRows.map Grid.ofRows
private theorem box12112_8_gram488_left_eq : splitChild? row12112Orientation.signs box12112_8_gram488_run0 0 0 2 3 (50968175895938) false = box12112_8_gram488_left := by decide +kernel

private def box12112_8_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram488_run0 0 0 2 3 (50968175895938) true).map Grid.toRows)
private def box12112_8_gram488_right : Option (Grid 12) := box12112_8_gram488_rightRows.map Grid.ofRows
private theorem box12112_8_gram488_right_eq : splitChild? row12112Orientation.signs box12112_8_gram488_run0 0 0 2 3 (50968175895938) true = box12112_8_gram488_right := by decide +kernel

private def box12112_8_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram488_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_8_gram489_run0 : Option (Grid 12) := box12112_8_gram489_run0Rows.map Grid.ofRows
private theorem box12112_8_gram489_run0_eq : (box12112_8_gram488_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_8_gram489_run0 := by decide +kernel

private theorem box12112_8_gram489_run : box12112_8_gram488_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_8_gram489_run0 :=
  box12112_8_gram489_run0_eq

def box12112_8_gram489 : Tree 12 := .close 2 0x63526532
private theorem box12112_8_gram489_checked : box12112_8_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram489_run (by decide +kernel)

private def box12112_8_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram488_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_8_gram490_run0 : Option (Grid 12) := box12112_8_gram490_run0Rows.map Grid.ofRows
private theorem box12112_8_gram490_run0_eq : (box12112_8_gram488_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_8_gram490_run0 := by decide +kernel

private theorem box12112_8_gram490_run : box12112_8_gram488_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_8_gram490_run0 :=
  box12112_8_gram490_run0_eq

def box12112_8_gram490 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_8_gram490_checked : box12112_8_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram490_run (by decide +kernel)

def box12112_8_gram488 : Tree 12 := .split 1 0x6582 2 3 (50968175895938) box12112_8_gram489 box12112_8_gram490
private theorem box12112_8_gram488_checked : box12112_8_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram488_run box12112_8_gram488_left_eq box12112_8_gram488_right_eq box12112_8_gram489_checked box12112_8_gram490_checked

def box12112_8_gram476 : Tree 12 := .split 2 0x61308673 2 8 (-64791291125861) box12112_8_gram477 box12112_8_gram488
private theorem box12112_8_gram476_checked : box12112_8_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram476_run box12112_8_gram476_left_eq box12112_8_gram476_right_eq box12112_8_gram477_checked box12112_8_gram488_checked

def box12112_8_gram456 : Tree 12 := .split 0 0x0 3 6 (60859746385644) box12112_8_gram457 box12112_8_gram476
private theorem box12112_8_gram456_checked : box12112_8_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram455_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram456_run box12112_8_gram456_left_eq box12112_8_gram456_right_eq box12112_8_gram457_checked box12112_8_gram476_checked

private def box12112_8_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram455_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_8_gram491_run0 : Option (Grid 12) := box12112_8_gram491_run0Rows.map Grid.ofRows
private theorem box12112_8_gram491_run0_eq : (box12112_8_gram455_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130)) = box12112_8_gram491_run0 := by decide +kernel

private theorem box12112_8_gram491_run : box12112_8_gram455_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130) = box12112_8_gram491_run0 :=
  box12112_8_gram491_run0_eq

private def box12112_8_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram491_run0 0 0 3 6 (60859746385644) false).map Grid.toRows)
private def box12112_8_gram491_left : Option (Grid 12) := box12112_8_gram491_leftRows.map Grid.ofRows
private theorem box12112_8_gram491_left_eq : splitChild? row12112Orientation.signs box12112_8_gram491_run0 0 0 3 6 (60859746385644) false = box12112_8_gram491_left := by decide +kernel

private def box12112_8_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram491_run0 0 0 3 6 (60859746385644) true).map Grid.toRows)
private def box12112_8_gram491_right : Option (Grid 12) := box12112_8_gram491_rightRows.map Grid.ofRows
private theorem box12112_8_gram491_right_eq : splitChild? row12112Orientation.signs box12112_8_gram491_run0 0 0 3 6 (60859746385644) true = box12112_8_gram491_right := by decide +kernel

private def box12112_8_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram491_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032))).map Grid.toRows)
private def box12112_8_gram492_run0 : Option (Grid 12) := box12112_8_gram492_run0Rows.map Grid.ofRows
private theorem box12112_8_gram492_run0_eq : (box12112_8_gram491_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032)) = box12112_8_gram492_run0 := by decide +kernel

private theorem box12112_8_gram492_run : box12112_8_gram491_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032) = box12112_8_gram492_run0 :=
  box12112_8_gram492_run0_eq

private def box12112_8_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram492_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram492_left : Option (Grid 12) := box12112_8_gram492_leftRows.map Grid.ofRows
private theorem box12112_8_gram492_left_eq : splitChild? row12112Orientation.signs box12112_8_gram492_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram492_left := by decide +kernel

private def box12112_8_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram492_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram492_right : Option (Grid 12) := box12112_8_gram492_rightRows.map Grid.ofRows
private theorem box12112_8_gram492_right_eq : splitChild? row12112Orientation.signs box12112_8_gram492_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram492_right := by decide +kernel

private def box12112_8_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram492_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_8_gram493_run0 : Option (Grid 12) := box12112_8_gram493_run0Rows.map Grid.ofRows
private theorem box12112_8_gram493_run0_eq : (box12112_8_gram492_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_8_gram493_run0 := by decide +kernel

private theorem box12112_8_gram493_run : box12112_8_gram492_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_8_gram493_run0 :=
  box12112_8_gram493_run0_eq

private def box12112_8_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram493_run0 0 0 3 6 (36761313329966) false).map Grid.toRows)
private def box12112_8_gram493_left : Option (Grid 12) := box12112_8_gram493_leftRows.map Grid.ofRows
private theorem box12112_8_gram493_left_eq : splitChild? row12112Orientation.signs box12112_8_gram493_run0 0 0 3 6 (36761313329966) false = box12112_8_gram493_left := by decide +kernel

private def box12112_8_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram493_run0 0 0 3 6 (36761313329966) true).map Grid.toRows)
private def box12112_8_gram493_right : Option (Grid 12) := box12112_8_gram493_rightRows.map Grid.ofRows
private theorem box12112_8_gram493_right_eq : splitChild? row12112Orientation.signs box12112_8_gram493_run0 0 0 3 6 (36761313329966) true = box12112_8_gram493_right := by decide +kernel

private def box12112_8_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram493_left.bind (run row12112Orientation.signs 3 0xb263b1626130))).map Grid.toRows)
private def box12112_8_gram494_run0 : Option (Grid 12) := box12112_8_gram494_run0Rows.map Grid.ofRows
private theorem box12112_8_gram494_run0_eq : (box12112_8_gram493_left.bind (run row12112Orientation.signs 3 0xb263b1626130)) = box12112_8_gram494_run0 := by decide +kernel

private theorem box12112_8_gram494_run : box12112_8_gram493_left.bind (run row12112Orientation.signs 3 0xb263b1626130) = box12112_8_gram494_run0 :=
  box12112_8_gram494_run0_eq

private def box12112_8_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram494_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram494_left : Option (Grid 12) := box12112_8_gram494_leftRows.map Grid.ofRows
private theorem box12112_8_gram494_left_eq : splitChild? row12112Orientation.signs box12112_8_gram494_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram494_left := by decide +kernel

private def box12112_8_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram494_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram494_right : Option (Grid 12) := box12112_8_gram494_rightRows.map Grid.ofRows
private theorem box12112_8_gram494_right_eq : splitChild? row12112Orientation.signs box12112_8_gram494_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram494_right := by decide +kernel

private def box12112_8_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram494_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_8_gram495_run0 : Option (Grid 12) := box12112_8_gram495_run0Rows.map Grid.ofRows
private theorem box12112_8_gram495_run0_eq : (box12112_8_gram494_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_8_gram495_run0 := by decide +kernel

private theorem box12112_8_gram495_run : box12112_8_gram494_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_8_gram495_run0 :=
  box12112_8_gram495_run0_eq

private def box12112_8_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram495_run0 0 0 3 6 (24712096802127) false).map Grid.toRows)
private def box12112_8_gram495_left : Option (Grid 12) := box12112_8_gram495_leftRows.map Grid.ofRows
private theorem box12112_8_gram495_left_eq : splitChild? row12112Orientation.signs box12112_8_gram495_run0 0 0 3 6 (24712096802127) false = box12112_8_gram495_left := by decide +kernel

private def box12112_8_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram495_run0 0 0 3 6 (24712096802127) true).map Grid.toRows)
private def box12112_8_gram495_right : Option (Grid 12) := box12112_8_gram495_rightRows.map Grid.ofRows
private theorem box12112_8_gram495_right_eq : splitChild? row12112Orientation.signs box12112_8_gram495_run0 0 0 3 6 (24712096802127) true = box12112_8_gram495_right := by decide +kernel

private def box12112_8_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram495_left.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b263b3728690b263b372b2637263b3727683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032))).map Grid.toRows)
private def box12112_8_gram496_run0 : Option (Grid 12) := box12112_8_gram496_run0Rows.map Grid.ofRows
private theorem box12112_8_gram496_run0_eq : (box12112_8_gram495_left.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b263b3728690b263b372b2637263b3727683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032)) = box12112_8_gram496_run0 := by decide +kernel

private def box12112_8_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram496_run0.bind (run row12112Orientation.signs 7 0xb26372638063b3727683b263b372))).map Grid.toRows)
private def box12112_8_gram496_run32 : Option (Grid 12) := box12112_8_gram496_run32Rows.map Grid.ofRows
private theorem box12112_8_gram496_run32_eq : (box12112_8_gram496_run0.bind (run row12112Orientation.signs 7 0xb26372638063b3727683b263b372)) = box12112_8_gram496_run32 := by decide +kernel

private theorem box12112_8_gram496_run : box12112_8_gram495_left.bind (run row12112Orientation.signs 39 0xb26372638063b3727683b263b3728690b263b372b2637263b3727683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032) = box12112_8_gram496_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb26372638063b3727683b263b3728690b263b372b2637263b3727683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032 box12112_8_gram496_run0_eq (box12112_8_gram496_run32_eq)

private def box12112_8_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram496_run32 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram496_left : Option (Grid 12) := box12112_8_gram496_leftRows.map Grid.ofRows
private theorem box12112_8_gram496_left_eq : splitChild? row12112Orientation.signs box12112_8_gram496_run32 0 0 2 8 (-99956054524324) false = box12112_8_gram496_left := by decide +kernel

private def box12112_8_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram496_run32 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram496_right : Option (Grid 12) := box12112_8_gram496_rightRows.map Grid.ofRows
private theorem box12112_8_gram496_right_eq : splitChild? row12112Orientation.signs box12112_8_gram496_run32 0 0 2 8 (-99956054524324) true = box12112_8_gram496_right := by decide +kernel

private def box12112_8_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram496_left.bind (run row12112Orientation.signs 32 0x8064648384638063406364536582608284914031432186905496429653869286908681939183806386926582938290829562936243919271907164808130928672839183718380638632813286908130))).map Grid.toRows)
private def box12112_8_gram497_run0 : Option (Grid 12) := box12112_8_gram497_run0Rows.map Grid.ofRows
private theorem box12112_8_gram497_run0_eq : (box12112_8_gram496_left.bind (run row12112Orientation.signs 32 0x8064648384638063406364536582608284914031432186905496429653869286908681939183806386926582938290829562936243919271907164808130928672839183718380638632813286908130)) = box12112_8_gram497_run0 := by decide +kernel

private def box12112_8_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram497_run0.bind (run row12112Orientation.signs 8 0x80646483846380634063645365826082))).map Grid.toRows)
private def box12112_8_gram497_run32 : Option (Grid 12) := box12112_8_gram497_run32Rows.map Grid.ofRows
private theorem box12112_8_gram497_run32_eq : (box12112_8_gram497_run0.bind (run row12112Orientation.signs 8 0x80646483846380634063645365826082)) = box12112_8_gram497_run32 := by decide +kernel

private theorem box12112_8_gram497_run : box12112_8_gram496_left.bind (run row12112Orientation.signs 40 0x8064648384638063406364536582608284914031432186905496429653869286908681939183806386926582938290829562936243919271907164808130928672839183718380638632813286908130) = box12112_8_gram497_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8064648384638063406364536582608284914031432186905496429653869286908681939183806386926582938290829562936243919271907164808130928672839183718380638632813286908130 box12112_8_gram497_run0_eq (box12112_8_gram497_run32_eq)

def box12112_8_gram497 : Tree 12 := .close 40 0x8064648384638063406364536582608284914031432186905496429653869286908681939183806386926582938290829562936243919271907164808130928672839183718380638632813286908130
private theorem box12112_8_gram497_checked : box12112_8_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram497_run (by decide +kernel)

private def box12112_8_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram496_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_8_gram498_run0 : Option (Grid 12) := box12112_8_gram498_run0Rows.map Grid.ofRows
private theorem box12112_8_gram498_run0_eq : (box12112_8_gram496_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132)) = box12112_8_gram498_run0 := by decide +kernel

private theorem box12112_8_gram498_run : box12112_8_gram496_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132) = box12112_8_gram498_run0 :=
  box12112_8_gram498_run0_eq

def box12112_8_gram498 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132
private theorem box12112_8_gram498_checked : box12112_8_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram496_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram498_run (by decide +kernel)

def box12112_8_gram496 : Tree 12 := .split 39 0xb26372638063b3727683b263b3728690b263b372b2637263b3727683b263726380638690b37676838063869080639071869090637063936292719071768391837063936290628632763265326032 2 8 (-99956054524324) box12112_8_gram497 box12112_8_gram498
private theorem box12112_8_gram496_checked : box12112_8_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram496_run box12112_8_gram496_left_eq box12112_8_gram496_right_eq box12112_8_gram497_checked box12112_8_gram498_checked

private def box12112_8_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram495_right.bind (run row12112Orientation.signs 25 0xb26372638063b3727683b263b3728690b2637263806376838690b37676838063869090717063768391839362906265326032))).map Grid.toRows)
private def box12112_8_gram499_run0 : Option (Grid 12) := box12112_8_gram499_run0Rows.map Grid.ofRows
private theorem box12112_8_gram499_run0_eq : (box12112_8_gram495_right.bind (run row12112Orientation.signs 25 0xb26372638063b3727683b263b3728690b2637263806376838690b37676838063869090717063768391839362906265326032)) = box12112_8_gram499_run0 := by decide +kernel

private theorem box12112_8_gram499_run : box12112_8_gram495_right.bind (run row12112Orientation.signs 25 0xb26372638063b3727683b263b3728690b2637263806376838690b37676838063869090717063768391839362906265326032) = box12112_8_gram499_run0 :=
  box12112_8_gram499_run0_eq

private def box12112_8_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram499_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram499_left : Option (Grid 12) := box12112_8_gram499_leftRows.map Grid.ofRows
private theorem box12112_8_gram499_left_eq : splitChild? row12112Orientation.signs box12112_8_gram499_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram499_left := by decide +kernel

private def box12112_8_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram499_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram499_right : Option (Grid 12) := box12112_8_gram499_rightRows.map Grid.ofRows
private theorem box12112_8_gram499_right_eq : splitChild? row12112Orientation.signs box12112_8_gram499_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram499_right := by decide +kernel

private def box12112_8_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram499_left.bind (run row12112Orientation.signs 15 0x632161946430439140319362439192717283918371839362813292718130))).map Grid.toRows)
private def box12112_8_gram500_run0 : Option (Grid 12) := box12112_8_gram500_run0Rows.map Grid.ofRows
private theorem box12112_8_gram500_run0_eq : (box12112_8_gram499_left.bind (run row12112Orientation.signs 15 0x632161946430439140319362439192717283918371839362813292718130)) = box12112_8_gram500_run0 := by decide +kernel

private theorem box12112_8_gram500_run : box12112_8_gram499_left.bind (run row12112Orientation.signs 15 0x632161946430439140319362439192717283918371839362813292718130) = box12112_8_gram500_run0 :=
  box12112_8_gram500_run0_eq

def box12112_8_gram500 : Tree 12 := .close 15 0x632161946430439140319362439192717283918371839362813292718130
private theorem box12112_8_gram500_checked : box12112_8_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram500_run (by decide +kernel)

private def box12112_8_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram499_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_8_gram501_run0 : Option (Grid 12) := box12112_8_gram501_run0Rows.map Grid.ofRows
private theorem box12112_8_gram501_run0_eq : (box12112_8_gram499_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132)) = box12112_8_gram501_run0 := by decide +kernel

private theorem box12112_8_gram501_run : box12112_8_gram499_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132) = box12112_8_gram501_run0 :=
  box12112_8_gram501_run0_eq

def box12112_8_gram501 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b2636582538291825182b37286328132
private theorem box12112_8_gram501_checked : box12112_8_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram501_run (by decide +kernel)

def box12112_8_gram499 : Tree 12 := .split 25 0xb26372638063b3727683b263b3728690b2637263806376838690b37676838063869090717063768391839362906265326032 2 8 (-99956054524324) box12112_8_gram500 box12112_8_gram501
private theorem box12112_8_gram499_checked : box12112_8_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram499_run box12112_8_gram499_left_eq box12112_8_gram499_right_eq box12112_8_gram500_checked box12112_8_gram501_checked

def box12112_8_gram495 : Tree 12 := .split 2 0x72838132 3 6 (24712096802127) box12112_8_gram496 box12112_8_gram499
private theorem box12112_8_gram495_checked : box12112_8_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram495_run box12112_8_gram495_left_eq box12112_8_gram495_right_eq box12112_8_gram496_checked box12112_8_gram499_checked

private def box12112_8_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram494_right.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8b387a8b5b873b563b26343b2b8326532b3875386b873b863b2636532b3875386b873b8636532b387b873b863b3875386b873b863b37286324285728386528132))).map Grid.toRows)
private def box12112_8_gram502_run0 : Option (Grid 12) := box12112_8_gram502_run0Rows.map Grid.ofRows
private theorem box12112_8_gram502_run0_eq : (box12112_8_gram494_right.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8b387a8b5b873b563b26343b2b8326532b3875386b873b863b2636532b3875386b873b8636532b387b873b863b3875386b873b863b37286324285728386528132)) = box12112_8_gram502_run0 := by decide +kernel

private def box12112_8_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram502_run0.bind (run row12112Orientation.signs 15 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8))).map Grid.toRows)
private def box12112_8_gram502_run32 : Option (Grid 12) := box12112_8_gram502_run32Rows.map Grid.ofRows
private theorem box12112_8_gram502_run32_eq : (box12112_8_gram502_run0.bind (run row12112Orientation.signs 15 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8)) = box12112_8_gram502_run32 := by decide +kernel

private theorem box12112_8_gram502_run : box12112_8_gram494_right.bind (run row12112Orientation.signs 47 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8b387a8b5b873b563b26343b2b8326532b3875386b873b863b2636532b3875386b873b8636532b387b873b863b3875386b873b863b37286324285728386528132) = box12112_8_gram502_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8b387a8b5b873b563b26343b2b8326532b3875386b873b863b2636532b3875386b873b8636532b387b873b863b3875386b873b863b37286324285728386528132 box12112_8_gram502_run0_eq (box12112_8_gram502_run32_eq)

def box12112_8_gram502 : Tree 12 := .close 47 0xb142b432b13242818431432143104210b38742a5b873b26340814031a2b8b387a8b5b873b563b26343b2b8326532b3875386b873b863b2636532b3875386b873b8636532b387b873b863b3875386b873b863b37286324285728386528132
private theorem box12112_8_gram502_checked : box12112_8_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram502_run (by decide +kernel)

def box12112_8_gram494 : Tree 12 := .split 3 0xb263b1626130 2 8 (-88234466724836) box12112_8_gram495 box12112_8_gram502
private theorem box12112_8_gram494_checked : box12112_8_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram494_run box12112_8_gram494_left_eq box12112_8_gram494_right_eq box12112_8_gram495_checked box12112_8_gram502_checked

private def box12112_8_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram493_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130))).map Grid.toRows)
private def box12112_8_gram503_run0 : Option (Grid 12) := box12112_8_gram503_run0Rows.map Grid.ofRows
private theorem box12112_8_gram503_run0_eq : (box12112_8_gram493_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130)) = box12112_8_gram503_run0 := by decide +kernel

private theorem box12112_8_gram503_run : box12112_8_gram493_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130) = box12112_8_gram503_run0 :=
  box12112_8_gram503_run0_eq

private def box12112_8_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram503_run0 0 0 2 8 (-88234466724836) false).map Grid.toRows)
private def box12112_8_gram503_left : Option (Grid 12) := box12112_8_gram503_leftRows.map Grid.ofRows
private theorem box12112_8_gram503_left_eq : splitChild? row12112Orientation.signs box12112_8_gram503_run0 0 0 2 8 (-88234466724836) false = box12112_8_gram503_left := by decide +kernel

private def box12112_8_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram503_run0 0 0 2 8 (-88234466724836) true).map Grid.toRows)
private def box12112_8_gram503_right : Option (Grid 12) := box12112_8_gram503_rightRows.map Grid.ofRows
private theorem box12112_8_gram503_right_eq : splitChild? row12112Orientation.signs box12112_8_gram503_run0 0 0 2 8 (-88234466724836) true = box12112_8_gram503_right := by decide +kernel

private def box12112_8_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram503_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_8_gram504_run0 : Option (Grid 12) := box12112_8_gram504_run0Rows.map Grid.ofRows
private theorem box12112_8_gram504_run0_eq : (box12112_8_gram503_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_8_gram504_run0 := by decide +kernel

private theorem box12112_8_gram504_run : box12112_8_gram503_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_8_gram504_run0 :=
  box12112_8_gram504_run0_eq

private def box12112_8_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram504_run0 0 0 3 6 (48810529857805) false).map Grid.toRows)
private def box12112_8_gram504_left : Option (Grid 12) := box12112_8_gram504_leftRows.map Grid.ofRows
private theorem box12112_8_gram504_left_eq : splitChild? row12112Orientation.signs box12112_8_gram504_run0 0 0 3 6 (48810529857805) false = box12112_8_gram504_left := by decide +kernel

private def box12112_8_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram504_run0 0 0 3 6 (48810529857805) true).map Grid.toRows)
private def box12112_8_gram504_right : Option (Grid 12) := box12112_8_gram504_rightRows.map Grid.ofRows
private theorem box12112_8_gram504_right_eq : splitChild? row12112Orientation.signs box12112_8_gram504_run0 0 0 3 6 (48810529857805) true = box12112_8_gram504_right := by decide +kernel

private def box12112_8_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram504_left.bind (run row12112Orientation.signs 18 0xb2637063b372b26372638063b37676838690806386909071706376839162906261326032))).map Grid.toRows)
private def box12112_8_gram505_run0 : Option (Grid 12) := box12112_8_gram505_run0Rows.map Grid.ofRows
private theorem box12112_8_gram505_run0_eq : (box12112_8_gram504_left.bind (run row12112Orientation.signs 18 0xb2637063b372b26372638063b37676838690806386909071706376839162906261326032)) = box12112_8_gram505_run0 := by decide +kernel

private theorem box12112_8_gram505_run : box12112_8_gram504_left.bind (run row12112Orientation.signs 18 0xb2637063b372b26372638063b37676838690806386909071706376839162906261326032) = box12112_8_gram505_run0 :=
  box12112_8_gram505_run0_eq

private def box12112_8_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram505_run0 0 0 2 8 (-99956054524324) false).map Grid.toRows)
private def box12112_8_gram505_left : Option (Grid 12) := box12112_8_gram505_leftRows.map Grid.ofRows
private theorem box12112_8_gram505_left_eq : splitChild? row12112Orientation.signs box12112_8_gram505_run0 0 0 2 8 (-99956054524324) false = box12112_8_gram505_left := by decide +kernel

private def box12112_8_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram505_run0 0 0 2 8 (-99956054524324) true).map Grid.toRows)
private def box12112_8_gram505_right : Option (Grid 12) := box12112_8_gram505_rightRows.map Grid.ofRows
private theorem box12112_8_gram505_right_eq : splitChild? row12112Orientation.signs box12112_8_gram505_run0 0 0 2 8 (-99956054524324) true = box12112_8_gram505_right := by decide +kernel

private def box12112_8_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram505_left.bind (run row12112Orientation.signs 21 0x632161946432432142104296403164808063439140318690908293624391927172839183936281329271))).map Grid.toRows)
private def box12112_8_gram506_run0 : Option (Grid 12) := box12112_8_gram506_run0Rows.map Grid.ofRows
private theorem box12112_8_gram506_run0_eq : (box12112_8_gram505_left.bind (run row12112Orientation.signs 21 0x632161946432432142104296403164808063439140318690908293624391927172839183936281329271)) = box12112_8_gram506_run0 := by decide +kernel

private theorem box12112_8_gram506_run : box12112_8_gram505_left.bind (run row12112Orientation.signs 21 0x632161946432432142104296403164808063439140318690908293624391927172839183936281329271) = box12112_8_gram506_run0 :=
  box12112_8_gram506_run0_eq

def box12112_8_gram506 : Tree 12 := .close 21 0x632161946432432142104296403164808063439140318690908293624391927172839183936281329271
private theorem box12112_8_gram506_checked : box12112_8_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram506_run (by decide +kernel)

private def box12112_8_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram505_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280))).map Grid.toRows)
private def box12112_8_gram507_run0 : Option (Grid 12) := box12112_8_gram507_run0Rows.map Grid.ofRows
private theorem box12112_8_gram507_run0_eq : (box12112_8_gram505_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280)) = box12112_8_gram507_run0 := by decide +kernel

private theorem box12112_8_gram507_run : box12112_8_gram505_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280) = box12112_8_gram507_run0 :=
  box12112_8_gram507_run0_eq

def box12112_8_gram507 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281327280
private theorem box12112_8_gram507_checked : box12112_8_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram507_run (by decide +kernel)

def box12112_8_gram505 : Tree 12 := .split 18 0xb2637063b372b26372638063b37676838690806386909071706376839162906261326032 2 8 (-99956054524324) box12112_8_gram506 box12112_8_gram507
private theorem box12112_8_gram505_checked : box12112_8_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram505_run box12112_8_gram505_left_eq box12112_8_gram505_right_eq box12112_8_gram506_checked box12112_8_gram507_checked

private def box12112_8_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram504_right.bind (run row12112Orientation.signs 17 0x61946430432142966480806340318690439190717063936276839162906261326032))).map Grid.toRows)
private def box12112_8_gram508_run0 : Option (Grid 12) := box12112_8_gram508_run0Rows.map Grid.ofRows
private theorem box12112_8_gram508_run0_eq : (box12112_8_gram504_right.bind (run row12112Orientation.signs 17 0x61946430432142966480806340318690439190717063936276839162906261326032)) = box12112_8_gram508_run0 := by decide +kernel

private theorem box12112_8_gram508_run : box12112_8_gram504_right.bind (run row12112Orientation.signs 17 0x61946430432142966480806340318690439190717063936276839162906261326032) = box12112_8_gram508_run0 :=
  box12112_8_gram508_run0_eq

def box12112_8_gram508 : Tree 12 := .close 17 0x61946430432142966480806340318690439190717063936276839162906261326032
private theorem box12112_8_gram508_checked : box12112_8_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram504_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram508_run (by decide +kernel)

def box12112_8_gram504 : Tree 12 := .split 2 0x92717283 3 6 (48810529857805) box12112_8_gram505 box12112_8_gram508
private theorem box12112_8_gram504_checked : box12112_8_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram503_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram504_run box12112_8_gram504_left_eq box12112_8_gram504_right_eq box12112_8_gram505_checked box12112_8_gram508_checked

private def box12112_8_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram503_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563658291626532b13261325132b38753869286b873b863b2638263658263826182b372863265327283b2636382538286528132))).map Grid.toRows)
private def box12112_8_gram509_run0 : Option (Grid 12) := box12112_8_gram509_run0Rows.map Grid.ofRows
private theorem box12112_8_gram509_run0_eq : (box12112_8_gram503_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563658291626532b13261325132b38753869286b873b863b2638263658263826182b372863265327283b2636382538286528132)) = box12112_8_gram509_run0 := by decide +kernel

private theorem box12112_8_gram509_run : box12112_8_gram503_right.bind (run row12112Orientation.signs 28 0xb1a5a194b563658291626532b13261325132b38753869286b873b863b2638263658263826182b372863265327283b2636382538286528132) = box12112_8_gram509_run0 :=
  box12112_8_gram509_run0_eq

def box12112_8_gram509 : Tree 12 := .close 28 0xb1a5a194b563658291626532b13261325132b38753869286b873b863b2638263658263826182b372863265327283b2636382538286528132
private theorem box12112_8_gram509_checked : box12112_8_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram509_run (by decide +kernel)

def box12112_8_gram503 : Tree 12 := .split 6 0xb1609163b063936265326130 2 8 (-88234466724836) box12112_8_gram504 box12112_8_gram509
private theorem box12112_8_gram503_checked : box12112_8_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram503_run box12112_8_gram503_left_eq box12112_8_gram503_right_eq box12112_8_gram504_checked box12112_8_gram509_checked

def box12112_8_gram493 : Tree 12 := .split 2 0x92717283 3 6 (36761313329966) box12112_8_gram494 box12112_8_gram503
private theorem box12112_8_gram493_checked : box12112_8_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram492_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram493_run box12112_8_gram493_left_eq box12112_8_gram493_right_eq box12112_8_gram494_checked box12112_8_gram503_checked

private def box12112_8_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram492_right.bind (run row12112Orientation.signs 17 0x71547483548274814381752184215186428572837183618381636382618286528132))).map Grid.toRows)
private def box12112_8_gram510_run0 : Option (Grid 12) := box12112_8_gram510_run0Rows.map Grid.ofRows
private theorem box12112_8_gram510_run0_eq : (box12112_8_gram492_right.bind (run row12112Orientation.signs 17 0x71547483548274814381752184215186428572837183618381636382618286528132)) = box12112_8_gram510_run0 := by decide +kernel

private theorem box12112_8_gram510_run : box12112_8_gram492_right.bind (run row12112Orientation.signs 17 0x71547483548274814381752184215186428572837183618381636382618286528132) = box12112_8_gram510_run0 :=
  box12112_8_gram510_run0_eq

def box12112_8_gram510 : Tree 12 := .close 17 0x71547483548274814381752184215186428572837183618381636382618286528132
private theorem box12112_8_gram510_checked : box12112_8_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram492_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram510_run (by decide +kernel)

def box12112_8_gram492 : Tree 12 := .split 6 0x513251205063865265326032 2 8 (-64791291125861) box12112_8_gram493 box12112_8_gram510
private theorem box12112_8_gram492_checked : box12112_8_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram492_run box12112_8_gram492_left_eq box12112_8_gram492_right_eq box12112_8_gram493_checked box12112_8_gram510_checked

private def box12112_8_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram491_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032))).map Grid.toRows)
private def box12112_8_gram511_run0 : Option (Grid 12) := box12112_8_gram511_run0Rows.map Grid.ofRows
private theorem box12112_8_gram511_run0_eq : (box12112_8_gram491_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032)) = box12112_8_gram511_run0 := by decide +kernel

private theorem box12112_8_gram511_run : box12112_8_gram491_right.bind (run row12112Orientation.signs 10 0x9162917090218673906292717263706361326032) = box12112_8_gram511_run0 :=
  box12112_8_gram511_run0_eq

private def box12112_8_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram511_run0 0 0 2 8 (-64791291125861) false).map Grid.toRows)
private def box12112_8_gram511_left : Option (Grid 12) := box12112_8_gram511_leftRows.map Grid.ofRows
private theorem box12112_8_gram511_left_eq : splitChild? row12112Orientation.signs box12112_8_gram511_run0 0 0 2 8 (-64791291125861) false = box12112_8_gram511_left := by decide +kernel

private def box12112_8_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram511_run0 0 0 2 8 (-64791291125861) true).map Grid.toRows)
private def box12112_8_gram511_right : Option (Grid 12) := box12112_8_gram511_rightRows.map Grid.ofRows
private theorem box12112_8_gram511_right_eq : splitChild? row12112Orientation.signs box12112_8_gram511_run0 0 0 2 8 (-64791291125861) true = box12112_8_gram511_right := by decide +kernel

private def box12112_8_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram511_left.bind (run row12112Orientation.signs 10 0x4210403151324391512050639362653292716582))).map Grid.toRows)
private def box12112_8_gram512_run0 : Option (Grid 12) := box12112_8_gram512_run0Rows.map Grid.ofRows
private theorem box12112_8_gram512_run0_eq : (box12112_8_gram511_left.bind (run row12112Orientation.signs 10 0x4210403151324391512050639362653292716582)) = box12112_8_gram512_run0 := by decide +kernel

private theorem box12112_8_gram512_run : box12112_8_gram511_left.bind (run row12112Orientation.signs 10 0x4210403151324391512050639362653292716582) = box12112_8_gram512_run0 :=
  box12112_8_gram512_run0_eq

private def box12112_8_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram512_run0 0 0 3 6 (84958179441322) false).map Grid.toRows)
private def box12112_8_gram512_left : Option (Grid 12) := box12112_8_gram512_leftRows.map Grid.ofRows
private theorem box12112_8_gram512_left_eq : splitChild? row12112Orientation.signs box12112_8_gram512_run0 0 0 3 6 (84958179441322) false = box12112_8_gram512_left := by decide +kernel

private def box12112_8_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram512_run0 0 0 3 6 (84958179441322) true).map Grid.toRows)
private def box12112_8_gram512_right : Option (Grid 12) := box12112_8_gram512_rightRows.map Grid.ofRows
private theorem box12112_8_gram512_right_eq : splitChild? row12112Orientation.signs box12112_8_gram512_run0 0 0 3 6 (84958179441322) true = box12112_8_gram512_right := by decide +kernel

private def box12112_8_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram512_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639362916261326032))).map Grid.toRows)
private def box12112_8_gram513_run0 : Option (Grid 12) := box12112_8_gram513_run0Rows.map Grid.ofRows
private theorem box12112_8_gram513_run0_eq : (box12112_8_gram512_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639362916261326032)) = box12112_8_gram513_run0 := by decide +kernel

private def box12112_8_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram513_run0.bind (run row12112Orientation.signs 7 0x71b2b142b432b261426143216430))).map Grid.toRows)
private def box12112_8_gram513_run32 : Option (Grid 12) := box12112_8_gram513_run32Rows.map Grid.ofRows
private theorem box12112_8_gram513_run32_eq : (box12112_8_gram513_run0.bind (run row12112Orientation.signs 7 0x71b2b142b432b261426143216430)) = box12112_8_gram513_run32 := by decide +kernel

private theorem box12112_8_gram513_run : box12112_8_gram512_left.bind (run row12112Orientation.signs 39 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639362916261326032) = box12112_8_gram513_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639362916261326032 box12112_8_gram513_run0_eq (box12112_8_gram513_run32_eq)

def box12112_8_gram513 : Tree 12 := .close 39 0x71b2b142b432b26142614321643042304296409661944031432164304230403143214210b1724391403172639362b132439192719071b120b1a4a1947683b2637263b06370639362916261326032
private theorem box12112_8_gram513_checked : box12112_8_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram513_run (by decide +kernel)

private def box12112_8_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram512_right.bind (run row12112Orientation.signs 32 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421432142304296b1a46194b172b43264324031432142304296b26340314321643042304210728540317521432172634391b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_8_gram514_run0 : Option (Grid 12) := box12112_8_gram514_run0Rows.map Grid.ofRows
private theorem box12112_8_gram514_run0_eq : (box12112_8_gram512_right.bind (run row12112Orientation.signs 32 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421432142304296b1a46194b172b43264324031432142304296b26340314321643042304210728540317521432172634391b120a1947683b0639362916261326032)) = box12112_8_gram514_run0 := by decide +kernel

private def box12112_8_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram514_run0.bind (run row12112Orientation.signs 16 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421))).map Grid.toRows)
private def box12112_8_gram514_run32 : Option (Grid 12) := box12112_8_gram514_run32Rows.map Grid.ofRows
private theorem box12112_8_gram514_run32_eq : (box12112_8_gram514_run0.bind (run row12112Orientation.signs 16 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421)) = box12112_8_gram514_run32 := by decide +kernel

private theorem box12112_8_gram514_run : box12112_8_gram512_right.bind (run row12112Orientation.signs 48 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421432142304296b1a46194b172b43264324031432142304296b26340314321643042304210728540317521432172634391b120a1947683b0639362916261326032) = box12112_8_gram514_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421432142304296b1a46194b172b43264324031432142304296b26340314321643042304210728540317521432172634391b120a1947683b0639362916261326032 box12112_8_gram514_run0_eq (box12112_8_gram514_run32_eq)

def box12112_8_gram514 : Tree 12 := .close 48 0x21b6b1946194b964b973b273b372b1729362b342b4326432b261926142616421432142304296b1a46194b172b43264324031432142304296b26340314321643042304210728540317521432172634391b120a1947683b0639362916261326032
private theorem box12112_8_gram514_checked : box12112_8_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram514_run (by decide +kernel)

def box12112_8_gram512 : Tree 12 := .split 10 0x4210403151324391512050639362653292716582 3 6 (84958179441322) box12112_8_gram513 box12112_8_gram514
private theorem box12112_8_gram512_checked : box12112_8_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram512_run box12112_8_gram512_left_eq box12112_8_gram512_right_eq box12112_8_gram513_checked box12112_8_gram514_checked

private def box12112_8_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram511_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_8_gram515_run0 : Option (Grid 12) := box12112_8_gram515_run0Rows.map Grid.ofRows
private theorem box12112_8_gram515_run0_eq : (box12112_8_gram511_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_8_gram515_run0 := by decide +kernel

private theorem box12112_8_gram515_run : box12112_8_gram511_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_8_gram515_run0 :=
  box12112_8_gram515_run0_eq

def box12112_8_gram515 : Tree 12 := .close 3 0x816286328132
private theorem box12112_8_gram515_checked : box12112_8_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram515_run (by decide +kernel)

def box12112_8_gram511 : Tree 12 := .split 10 0x9162917090218673906292717263706361326032 2 8 (-64791291125861) box12112_8_gram512 box12112_8_gram515
private theorem box12112_8_gram511_checked : box12112_8_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram511_run box12112_8_gram511_left_eq box12112_8_gram511_right_eq box12112_8_gram512_checked box12112_8_gram515_checked

def box12112_8_gram491 : Tree 12 := .split 14 0x32102130421032102130321021303210213061203210425372302130 3 6 (60859746385644) box12112_8_gram492 box12112_8_gram511
private theorem box12112_8_gram491_checked : box12112_8_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram491_run box12112_8_gram491_left_eq box12112_8_gram491_right_eq box12112_8_gram492_checked box12112_8_gram511_checked

def box12112_8_gram455 : Tree 12 := .split 0 0x0 2 3 (84031411863967) box12112_8_gram456 box12112_8_gram491
theorem box12112_8_gram455_checked : box12112_8_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram455_run box12112_8_gram455_left_eq box12112_8_gram455_right_eq box12112_8_gram456_checked box12112_8_gram491_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_2_gram347_run : box12112_2_gram251_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram251_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram251_right

private def box12112_2_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram251_right 0 0 2 3 (81611448964875) false).map Grid.toRows)
private def box12112_2_gram347_left : Option (Grid 12) := box12112_2_gram347_leftRows.map Grid.ofRows
private theorem box12112_2_gram347_left_eq : splitChild? row12112Orientation.signs box12112_2_gram251_right 0 0 2 3 (81611448964875) false = box12112_2_gram347_left := by decide +kernel

private def box12112_2_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram251_right 0 0 2 3 (81611448964875) true).map Grid.toRows)
private def box12112_2_gram347_right : Option (Grid 12) := box12112_2_gram347_rightRows.map Grid.ofRows
private theorem box12112_2_gram347_right_eq : splitChild? row12112Orientation.signs box12112_2_gram251_right 0 0 2 3 (81611448964875) true = box12112_2_gram347_right := by decide +kernel

private theorem box12112_2_gram348_run : box12112_2_gram347_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram347_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram347_left

private def box12112_2_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram347_left 0 0 3 6 (58779072844155) false).map Grid.toRows)
private def box12112_2_gram348_left : Option (Grid 12) := box12112_2_gram348_leftRows.map Grid.ofRows
private theorem box12112_2_gram348_left_eq : splitChild? row12112Orientation.signs box12112_2_gram347_left 0 0 3 6 (58779072844155) false = box12112_2_gram348_left := by decide +kernel

private def box12112_2_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram347_left 0 0 3 6 (58779072844155) true).map Grid.toRows)
private def box12112_2_gram348_right : Option (Grid 12) := box12112_2_gram348_rightRows.map Grid.ofRows
private theorem box12112_2_gram348_right_eq : splitChild? row12112Orientation.signs box12112_2_gram347_left 0 0 3 6 (58779072844155) true = box12112_2_gram348_right := by decide +kernel

private def box12112_2_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram348_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_2_gram349_run0 : Option (Grid 12) := box12112_2_gram349_run0Rows.map Grid.ofRows
private theorem box12112_2_gram349_run0_eq : (box12112_2_gram348_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_2_gram349_run0 := by decide +kernel

private theorem box12112_2_gram349_run : box12112_2_gram348_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_2_gram349_run0 :=
  box12112_2_gram349_run0_eq

private def box12112_2_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram349_run0 0 0 2 8 (-64669974946439) false).map Grid.toRows)
private def box12112_2_gram349_left : Option (Grid 12) := box12112_2_gram349_leftRows.map Grid.ofRows
private theorem box12112_2_gram349_left_eq : splitChild? row12112Orientation.signs box12112_2_gram349_run0 0 0 2 8 (-64669974946439) false = box12112_2_gram349_left := by decide +kernel

private def box12112_2_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram349_run0 0 0 2 8 (-64669974946439) true).map Grid.toRows)
private def box12112_2_gram349_right : Option (Grid 12) := box12112_2_gram349_rightRows.map Grid.ofRows
private theorem box12112_2_gram349_right_eq : splitChild? row12112Orientation.signs box12112_2_gram349_run0 0 0 2 8 (-64669974946439) true = box12112_2_gram349_right := by decide +kernel

private theorem box12112_2_gram350_run : box12112_2_gram349_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram349_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram349_left

private def box12112_2_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram349_left 0 0 2 3 (48146091597257) false).map Grid.toRows)
private def box12112_2_gram350_left : Option (Grid 12) := box12112_2_gram350_leftRows.map Grid.ofRows
private theorem box12112_2_gram350_left_eq : splitChild? row12112Orientation.signs box12112_2_gram349_left 0 0 2 3 (48146091597257) false = box12112_2_gram350_left := by decide +kernel

private def box12112_2_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram349_left 0 0 2 3 (48146091597257) true).map Grid.toRows)
private def box12112_2_gram350_right : Option (Grid 12) := box12112_2_gram350_rightRows.map Grid.ofRows
private theorem box12112_2_gram350_right_eq : splitChild? row12112Orientation.signs box12112_2_gram349_left 0 0 2 3 (48146091597257) true = box12112_2_gram350_right := by decide +kernel

private def box12112_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram350_left.bind (run row12112Orientation.signs 5 0x86323286638286526532))).map Grid.toRows)
private def box12112_2_gram351_run0 : Option (Grid 12) := box12112_2_gram351_run0Rows.map Grid.ofRows
private theorem box12112_2_gram351_run0_eq : (box12112_2_gram350_left.bind (run row12112Orientation.signs 5 0x86323286638286526532)) = box12112_2_gram351_run0 := by decide +kernel

private theorem box12112_2_gram351_run : box12112_2_gram350_left.bind (run row12112Orientation.signs 5 0x86323286638286526532) = box12112_2_gram351_run0 :=
  box12112_2_gram351_run0_eq

def box12112_2_gram351 : Tree 12 := .close 5 0x86323286638286526532
private theorem box12112_2_gram351_checked : box12112_2_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram351_run (by decide +kernel)

private def box12112_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram350_right.bind (run row12112Orientation.signs 5 0x51628652653261322130))).map Grid.toRows)
private def box12112_2_gram352_run0 : Option (Grid 12) := box12112_2_gram352_run0Rows.map Grid.ofRows
private theorem box12112_2_gram352_run0_eq : (box12112_2_gram350_right.bind (run row12112Orientation.signs 5 0x51628652653261322130)) = box12112_2_gram352_run0 := by decide +kernel

private theorem box12112_2_gram352_run : box12112_2_gram350_right.bind (run row12112Orientation.signs 5 0x51628652653261322130) = box12112_2_gram352_run0 :=
  box12112_2_gram352_run0_eq

private def box12112_2_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram352_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram352_left : Option (Grid 12) := box12112_2_gram352_leftRows.map Grid.ofRows
private theorem box12112_2_gram352_left_eq : splitChild? row12112Orientation.signs box12112_2_gram352_run0 0 0 3 6 (34518578818362) false = box12112_2_gram352_left := by decide +kernel

private def box12112_2_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram352_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram352_right : Option (Grid 12) := box12112_2_gram352_rightRows.map Grid.ofRows
private theorem box12112_2_gram352_right_eq : splitChild? row12112Orientation.signs box12112_2_gram352_run0 0 0 3 6 (34518578818362) true = box12112_2_gram352_right := by decide +kernel

private def box12112_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram352_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_2_gram353_run0 : Option (Grid 12) := box12112_2_gram353_run0Rows.map Grid.ofRows
private theorem box12112_2_gram353_run0_eq : (box12112_2_gram352_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_2_gram353_run0 := by decide +kernel

private theorem box12112_2_gram353_run : box12112_2_gram352_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_2_gram353_run0 :=
  box12112_2_gram353_run0_eq

private def box12112_2_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram353_run0 0 0 2 8 (-87090680280358) false).map Grid.toRows)
private def box12112_2_gram353_left : Option (Grid 12) := box12112_2_gram353_leftRows.map Grid.ofRows
private theorem box12112_2_gram353_left_eq : splitChild? row12112Orientation.signs box12112_2_gram353_run0 0 0 2 8 (-87090680280358) false = box12112_2_gram353_left := by decide +kernel

private def box12112_2_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram353_run0 0 0 2 8 (-87090680280358) true).map Grid.toRows)
private def box12112_2_gram353_right : Option (Grid 12) := box12112_2_gram353_rightRows.map Grid.ofRows
private theorem box12112_2_gram353_right_eq : splitChild? row12112Orientation.signs box12112_2_gram353_run0 0 0 2 8 (-87090680280358) true = box12112_2_gram353_right := by decide +kernel

private theorem box12112_2_gram354_run : box12112_2_gram353_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram353_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram353_left

private def box12112_2_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram353_left 0 0 2 3 (64878770281066) false).map Grid.toRows)
private def box12112_2_gram354_left : Option (Grid 12) := box12112_2_gram354_leftRows.map Grid.ofRows
private theorem box12112_2_gram354_left_eq : splitChild? row12112Orientation.signs box12112_2_gram353_left 0 0 2 3 (64878770281066) false = box12112_2_gram354_left := by decide +kernel

private def box12112_2_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram353_left 0 0 2 3 (64878770281066) true).map Grid.toRows)
private def box12112_2_gram354_right : Option (Grid 12) := box12112_2_gram354_rightRows.map Grid.ofRows
private theorem box12112_2_gram354_right_eq : splitChild? row12112Orientation.signs box12112_2_gram353_left 0 0 2 3 (64878770281066) true = box12112_2_gram354_right := by decide +kernel

private def box12112_2_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram354_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132))).map Grid.toRows)
private def box12112_2_gram355_run0 : Option (Grid 12) := box12112_2_gram355_run0Rows.map Grid.ofRows
private theorem box12112_2_gram355_run0_eq : (box12112_2_gram354_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132)) = box12112_2_gram355_run0 := by decide +kernel

private theorem box12112_2_gram355_run : box12112_2_gram354_left.bind (run row12112Orientation.signs 6 0x819491828461863281326132) = box12112_2_gram355_run0 :=
  box12112_2_gram355_run0_eq

def box12112_2_gram355 : Tree 12 := .close 6 0x819491828461863281326132
private theorem box12112_2_gram355_checked : box12112_2_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram355_run (by decide +kernel)

private def box12112_2_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram354_right.bind (run row12112Orientation.signs 26 0x32b6b273b372b321b1a5b563b263b372b172653271325386b276a19476837283726391825182b162863265328132613251322130))).map Grid.toRows)
private def box12112_2_gram356_run0 : Option (Grid 12) := box12112_2_gram356_run0Rows.map Grid.ofRows
private theorem box12112_2_gram356_run0_eq : (box12112_2_gram354_right.bind (run row12112Orientation.signs 26 0x32b6b273b372b321b1a5b563b263b372b172653271325386b276a19476837283726391825182b162863265328132613251322130)) = box12112_2_gram356_run0 := by decide +kernel

private theorem box12112_2_gram356_run : box12112_2_gram354_right.bind (run row12112Orientation.signs 26 0x32b6b273b372b321b1a5b563b263b372b172653271325386b276a19476837283726391825182b162863265328132613251322130) = box12112_2_gram356_run0 :=
  box12112_2_gram356_run0_eq

def box12112_2_gram356 : Tree 12 := .close 26 0x32b6b273b372b321b1a5b563b263b372b172653271325386b276a19476837283726391825182b162863265328132613251322130
private theorem box12112_2_gram356_checked : box12112_2_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram356_run (by decide +kernel)

def box12112_2_gram354 : Tree 12 := .split 0 0x0 2 3 (64878770281066) box12112_2_gram355 box12112_2_gram356
private theorem box12112_2_gram354_checked : box12112_2_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram354_run box12112_2_gram354_left_eq box12112_2_gram354_right_eq box12112_2_gram355_checked box12112_2_gram356_checked

private def box12112_2_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram353_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652))).map Grid.toRows)
private def box12112_2_gram357_run0 : Option (Grid 12) := box12112_2_gram357_run0Rows.map Grid.ofRows
private theorem box12112_2_gram357_run0_eq : (box12112_2_gram353_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652)) = box12112_2_gram357_run0 := by decide +kernel

private theorem box12112_2_gram357_run : box12112_2_gram353_right.bind (run row12112Orientation.signs 9 0x76b37683863263b7b3767683863263828652) = box12112_2_gram357_run0 :=
  box12112_2_gram357_run0_eq

def box12112_2_gram357 : Tree 12 := .close 9 0x76b37683863263b7b3767683863263828652
private theorem box12112_2_gram357_checked : box12112_2_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram353_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram357_run (by decide +kernel)

def box12112_2_gram353 : Tree 12 := .split 1 0x7683 2 8 (-87090680280358) box12112_2_gram354 box12112_2_gram357
private theorem box12112_2_gram353_checked : box12112_2_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram353_run box12112_2_gram353_left_eq box12112_2_gram353_right_eq box12112_2_gram354_checked box12112_2_gram357_checked

private def box12112_2_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram352_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_2_gram358_run0 : Option (Grid 12) := box12112_2_gram358_run0Rows.map Grid.ofRows
private theorem box12112_2_gram358_run0_eq : (box12112_2_gram352_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_2_gram358_run0 := by decide +kernel

private theorem box12112_2_gram358_run : box12112_2_gram352_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_2_gram358_run0 :=
  box12112_2_gram358_run0_eq

private def box12112_2_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram358_run0 0 0 2 8 (-87090680280358) false).map Grid.toRows)
private def box12112_2_gram358_left : Option (Grid 12) := box12112_2_gram358_leftRows.map Grid.ofRows
private theorem box12112_2_gram358_left_eq : splitChild? row12112Orientation.signs box12112_2_gram358_run0 0 0 2 8 (-87090680280358) false = box12112_2_gram358_left := by decide +kernel

private def box12112_2_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram358_run0 0 0 2 8 (-87090680280358) true).map Grid.toRows)
private def box12112_2_gram358_right : Option (Grid 12) := box12112_2_gram358_rightRows.map Grid.ofRows
private theorem box12112_2_gram358_right_eq : splitChild? row12112Orientation.signs box12112_2_gram358_run0 0 0 2 8 (-87090680280358) true = box12112_2_gram358_right := by decide +kernel

private theorem box12112_2_gram359_run : box12112_2_gram358_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram358_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram358_left

private def box12112_2_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram358_left 0 0 2 3 (64878770281066) false).map Grid.toRows)
private def box12112_2_gram359_left : Option (Grid 12) := box12112_2_gram359_leftRows.map Grid.ofRows
private theorem box12112_2_gram359_left_eq : splitChild? row12112Orientation.signs box12112_2_gram358_left 0 0 2 3 (64878770281066) false = box12112_2_gram359_left := by decide +kernel

private def box12112_2_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram358_left 0 0 2 3 (64878770281066) true).map Grid.toRows)
private def box12112_2_gram359_right : Option (Grid 12) := box12112_2_gram359_rightRows.map Grid.ofRows
private theorem box12112_2_gram359_right_eq : splitChild? row12112Orientation.signs box12112_2_gram358_left 0 0 2 3 (64878770281066) true = box12112_2_gram359_right := by decide +kernel

private def box12112_2_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram359_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_2_gram360_run0 : Option (Grid 12) := box12112_2_gram360_run0Rows.map Grid.ofRows
private theorem box12112_2_gram360_run0_eq : (box12112_2_gram359_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_2_gram360_run0 := by decide +kernel

private theorem box12112_2_gram360_run : box12112_2_gram359_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_2_gram360_run0 :=
  box12112_2_gram360_run0_eq

def box12112_2_gram360 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_2_gram360_checked : box12112_2_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram360_run (by decide +kernel)

private def box12112_2_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram359_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291627281927172837183b26391825182b1628132613251322130))).map Grid.toRows)
private def box12112_2_gram361_run0 : Option (Grid 12) := box12112_2_gram361_run0Rows.map Grid.ofRows
private theorem box12112_2_gram361_run0_eq : (box12112_2_gram359_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291627281927172837183b26391825182b1628132613251322130)) = box12112_2_gram361_run0 := by decide +kernel

private theorem box12112_2_gram361_run : box12112_2_gram359_right.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b263b37291627281927172837183b26391825182b1628132613251322130) = box12112_2_gram361_run0 :=
  box12112_2_gram361_run0_eq

def box12112_2_gram361 : Tree 12 := .close 19 0x21b7b1a5a194b563b263b37291627281927172837183b26391825182b1628132613251322130
private theorem box12112_2_gram361_checked : box12112_2_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram361_run (by decide +kernel)

def box12112_2_gram359 : Tree 12 := .split 0 0x0 2 3 (64878770281066) box12112_2_gram360 box12112_2_gram361
private theorem box12112_2_gram359_checked : box12112_2_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram358_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram359_run box12112_2_gram359_left_eq box12112_2_gram359_right_eq box12112_2_gram360_checked box12112_2_gram361_checked

private def box12112_2_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram358_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_2_gram362_run0 : Option (Grid 12) := box12112_2_gram362_run0Rows.map Grid.ofRows
private theorem box12112_2_gram362_run0_eq : (box12112_2_gram358_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_2_gram362_run0 := by decide +kernel

private theorem box12112_2_gram362_run : box12112_2_gram358_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_2_gram362_run0 :=
  box12112_2_gram362_run0_eq

def box12112_2_gram362 : Tree 12 := .close 1 0x8632
private theorem box12112_2_gram362_checked : box12112_2_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram362_run (by decide +kernel)

def box12112_2_gram358 : Tree 12 := .split 2 0x86526532 2 8 (-87090680280358) box12112_2_gram359 box12112_2_gram362
private theorem box12112_2_gram358_checked : box12112_2_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram358_run box12112_2_gram358_left_eq box12112_2_gram358_right_eq box12112_2_gram359_checked box12112_2_gram362_checked

def box12112_2_gram352 : Tree 12 := .split 5 0x51628652653261322130 3 6 (34518578818362) box12112_2_gram353 box12112_2_gram358
private theorem box12112_2_gram352_checked : box12112_2_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram352_run box12112_2_gram352_left_eq box12112_2_gram352_right_eq box12112_2_gram353_checked box12112_2_gram358_checked

def box12112_2_gram350 : Tree 12 := .split 0 0x0 2 3 (48146091597257) box12112_2_gram351 box12112_2_gram352
private theorem box12112_2_gram350_checked : box12112_2_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram350_run box12112_2_gram350_left_eq box12112_2_gram350_right_eq box12112_2_gram351_checked box12112_2_gram352_checked

private def box12112_2_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram349_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_2_gram363_run0 : Option (Grid 12) := box12112_2_gram363_run0Rows.map Grid.ofRows
private theorem box12112_2_gram363_run0_eq : (box12112_2_gram349_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_2_gram363_run0 := by decide +kernel

private theorem box12112_2_gram363_run : box12112_2_gram349_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_2_gram363_run0 :=
  box12112_2_gram363_run0_eq

def box12112_2_gram363 : Tree 12 := .close 2 0x86528632
private theorem box12112_2_gram363_checked : box12112_2_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram349_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram363_run (by decide +kernel)

def box12112_2_gram349 : Tree 12 := .split 3 0x613065326032 2 8 (-64669974946439) box12112_2_gram350 box12112_2_gram363
private theorem box12112_2_gram349_checked : box12112_2_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram348_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram349_run box12112_2_gram349_left_eq box12112_2_gram349_right_eq box12112_2_gram350_checked box12112_2_gram363_checked

private def box12112_2_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram348_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_2_gram364_run0 : Option (Grid 12) := box12112_2_gram364_run0Rows.map Grid.ofRows
private theorem box12112_2_gram364_run0_eq : (box12112_2_gram348_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_2_gram364_run0 := by decide +kernel

private theorem box12112_2_gram364_run : box12112_2_gram348_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_2_gram364_run0 :=
  box12112_2_gram364_run0_eq

private def box12112_2_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram364_run0 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram364_left : Option (Grid 12) := box12112_2_gram364_leftRows.map Grid.ofRows
private theorem box12112_2_gram364_left_eq : splitChild? row12112Orientation.signs box12112_2_gram364_run0 0 0 2 8 (-62096059921958) false = box12112_2_gram364_left := by decide +kernel

private def box12112_2_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram364_run0 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram364_right : Option (Grid 12) := box12112_2_gram364_rightRows.map Grid.ofRows
private theorem box12112_2_gram364_right_eq : splitChild? row12112Orientation.signs box12112_2_gram364_run0 0 0 2 8 (-62096059921958) true = box12112_2_gram364_right := by decide +kernel

private def box12112_2_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram364_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_2_gram365_run0 : Option (Grid 12) := box12112_2_gram365_run0Rows.map Grid.ofRows
private theorem box12112_2_gram365_run0_eq : (box12112_2_gram364_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_2_gram365_run0 := by decide +kernel

private theorem box12112_2_gram365_run : box12112_2_gram364_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_2_gram365_run0 :=
  box12112_2_gram365_run0_eq

private def box12112_2_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram365_run0 0 0 2 3 (48146091597257) false).map Grid.toRows)
private def box12112_2_gram365_left : Option (Grid 12) := box12112_2_gram365_leftRows.map Grid.ofRows
private theorem box12112_2_gram365_left_eq : splitChild? row12112Orientation.signs box12112_2_gram365_run0 0 0 2 3 (48146091597257) false = box12112_2_gram365_left := by decide +kernel

private def box12112_2_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram365_run0 0 0 2 3 (48146091597257) true).map Grid.toRows)
private def box12112_2_gram365_right : Option (Grid 12) := box12112_2_gram365_rightRows.map Grid.ofRows
private theorem box12112_2_gram365_right_eq : splitChild? row12112Orientation.signs box12112_2_gram365_run0 0 0 2 3 (48146091597257) true = box12112_2_gram365_right := by decide +kernel

private def box12112_2_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram365_left.bind (run row12112Orientation.signs 5 0x80628652863265326032))).map Grid.toRows)
private def box12112_2_gram366_run0 : Option (Grid 12) := box12112_2_gram366_run0Rows.map Grid.ofRows
private theorem box12112_2_gram366_run0_eq : (box12112_2_gram365_left.bind (run row12112Orientation.signs 5 0x80628652863265326032)) = box12112_2_gram366_run0 := by decide +kernel

private theorem box12112_2_gram366_run : box12112_2_gram365_left.bind (run row12112Orientation.signs 5 0x80628652863265326032) = box12112_2_gram366_run0 :=
  box12112_2_gram366_run0_eq

def box12112_2_gram366 : Tree 12 := .close 5 0x80628652863265326032
private theorem box12112_2_gram366_checked : box12112_2_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram365_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram366_run (by decide +kernel)

private def box12112_2_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram365_right.bind (run row12112Orientation.signs 7 0x8152513251205063653260322130))).map Grid.toRows)
private def box12112_2_gram367_run0 : Option (Grid 12) := box12112_2_gram367_run0Rows.map Grid.ofRows
private theorem box12112_2_gram367_run0_eq : (box12112_2_gram365_right.bind (run row12112Orientation.signs 7 0x8152513251205063653260322130)) = box12112_2_gram367_run0 := by decide +kernel

private theorem box12112_2_gram367_run : box12112_2_gram365_right.bind (run row12112Orientation.signs 7 0x8152513251205063653260322130) = box12112_2_gram367_run0 :=
  box12112_2_gram367_run0_eq

private def box12112_2_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram367_run0 0 0 3 6 (83039566869948) false).map Grid.toRows)
private def box12112_2_gram367_left : Option (Grid 12) := box12112_2_gram367_leftRows.map Grid.ofRows
private theorem box12112_2_gram367_left_eq : splitChild? row12112Orientation.signs box12112_2_gram367_run0 0 0 3 6 (83039566869948) false = box12112_2_gram367_left := by decide +kernel

private def box12112_2_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram367_run0 0 0 3 6 (83039566869948) true).map Grid.toRows)
private def box12112_2_gram367_right : Option (Grid 12) := box12112_2_gram367_rightRows.map Grid.ofRows
private theorem box12112_2_gram367_right_eq : splitChild? row12112Orientation.signs box12112_2_gram367_run0 0 0 3 6 (83039566869948) true = box12112_2_gram367_right := by decide +kernel

private def box12112_2_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram367_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532))).map Grid.toRows)
private def box12112_2_gram368_run0 : Option (Grid 12) := box12112_2_gram368_run0Rows.map Grid.ofRows
private theorem box12112_2_gram368_run0_eq : (box12112_2_gram367_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532)) = box12112_2_gram368_run0 := by decide +kernel

private theorem box12112_2_gram368_run : box12112_2_gram367_left.bind (run row12112Orientation.signs 7 0x7285756372637683b26386526532) = box12112_2_gram368_run0 :=
  box12112_2_gram368_run0_eq

private def box12112_2_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram368_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram368_left : Option (Grid 12) := box12112_2_gram368_leftRows.map Grid.ofRows
private theorem box12112_2_gram368_left_eq : splitChild? row12112Orientation.signs box12112_2_gram368_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram368_left := by decide +kernel

private def box12112_2_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram368_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram368_right : Option (Grid 12) := box12112_2_gram368_rightRows.map Grid.ofRows
private theorem box12112_2_gram368_right_eq : splitChild? row12112Orientation.signs box12112_2_gram368_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram368_right := by decide +kernel

private def box12112_2_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram368_left.bind (run row12112Orientation.signs 32 0xb142b432b1324251432121305496429695869286328642a5b26363828632a2b8a8b586b3b873b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063))).map Grid.toRows)
private def box12112_2_gram369_run0 : Option (Grid 12) := box12112_2_gram369_run0Rows.map Grid.ofRows
private theorem box12112_2_gram369_run0_eq : (box12112_2_gram368_left.bind (run row12112Orientation.signs 32 0xb142b432b1324251432121305496429695869286328642a5b26363828632a2b8a8b586b3b873b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063)) = box12112_2_gram369_run0 := by decide +kernel

private def box12112_2_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram369_run0.bind (run row12112Orientation.signs 15 0xb142b432b1324251432121305496429695869286328642a5b26363828632))).map Grid.toRows)
private def box12112_2_gram369_run32 : Option (Grid 12) := box12112_2_gram369_run32Rows.map Grid.ofRows
private theorem box12112_2_gram369_run32_eq : (box12112_2_gram369_run0.bind (run row12112Orientation.signs 15 0xb142b432b1324251432121305496429695869286328642a5b26363828632)) = box12112_2_gram369_run32 := by decide +kernel

private theorem box12112_2_gram369_run : box12112_2_gram368_left.bind (run row12112Orientation.signs 47 0xb142b432b1324251432121305496429695869286328642a5b26363828632a2b8a8b586b3b873b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063) = box12112_2_gram369_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb142b432b1324251432121305496429695869286328642a5b26363828632a2b8a8b586b3b873b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063 box12112_2_gram369_run0_eq (box12112_2_gram369_run32_eq)

def box12112_2_gram369 : Tree 12 := .close 47 0xb142b432b1324251432121305496429695869286328642a5b26363828632a2b8a8b586b3b873b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b372b1207283b063
private theorem box12112_2_gram369_checked : box12112_2_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram369_run (by decide +kernel)

private def box12112_2_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram368_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_2_gram370_run0 : Option (Grid 12) := box12112_2_gram370_run0Rows.map Grid.ofRows
private theorem box12112_2_gram370_run0_eq : (box12112_2_gram368_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_2_gram370_run0 := by decide +kernel

private theorem box12112_2_gram370_run : box12112_2_gram368_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_2_gram370_run0 :=
  box12112_2_gram370_run0_eq

def box12112_2_gram370 : Tree 12 := .close 2 0x86328620
private theorem box12112_2_gram370_checked : box12112_2_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram370_run (by decide +kernel)

def box12112_2_gram368 : Tree 12 := .split 7 0x7285756372637683b26386526532 2 8 (-85803722768117) box12112_2_gram369 box12112_2_gram370
private theorem box12112_2_gram368_checked : box12112_2_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram368_run box12112_2_gram368_left_eq box12112_2_gram368_right_eq box12112_2_gram369_checked box12112_2_gram370_checked

private def box12112_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram367_right.bind (run row12112Orientation.signs 11 0x31828152813282318130816280628652863261326032))).map Grid.toRows)
private def box12112_2_gram371_run0 : Option (Grid 12) := box12112_2_gram371_run0Rows.map Grid.ofRows
private theorem box12112_2_gram371_run0_eq : (box12112_2_gram367_right.bind (run row12112Orientation.signs 11 0x31828152813282318130816280628652863261326032)) = box12112_2_gram371_run0 := by decide +kernel

private theorem box12112_2_gram371_run : box12112_2_gram367_right.bind (run row12112Orientation.signs 11 0x31828152813282318130816280628652863261326032) = box12112_2_gram371_run0 :=
  box12112_2_gram371_run0_eq

def box12112_2_gram371 : Tree 12 := .close 11 0x31828152813282318130816280628652863261326032
private theorem box12112_2_gram371_checked : box12112_2_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram367_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram371_run (by decide +kernel)

def box12112_2_gram367 : Tree 12 := .split 7 0x8152513251205063653260322130 3 6 (83039566869948) box12112_2_gram368 box12112_2_gram371
private theorem box12112_2_gram367_checked : box12112_2_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram367_run box12112_2_gram367_left_eq box12112_2_gram367_right_eq box12112_2_gram368_checked box12112_2_gram371_checked

def box12112_2_gram365 : Tree 12 := .split 1 0x6582 2 3 (48146091597257) box12112_2_gram366 box12112_2_gram367
private theorem box12112_2_gram365_checked : box12112_2_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram364_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram365_run box12112_2_gram365_left_eq box12112_2_gram365_right_eq box12112_2_gram366_checked box12112_2_gram367_checked

private def box12112_2_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram364_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_2_gram372_run0 : Option (Grid 12) := box12112_2_gram372_run0Rows.map Grid.ofRows
private theorem box12112_2_gram372_run0_eq : (box12112_2_gram364_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_2_gram372_run0 := by decide +kernel

private theorem box12112_2_gram372_run : box12112_2_gram364_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_2_gram372_run0 :=
  box12112_2_gram372_run0_eq

private def box12112_2_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram372_run0 0 0 2 3 (48146091597257) false).map Grid.toRows)
private def box12112_2_gram372_left : Option (Grid 12) := box12112_2_gram372_leftRows.map Grid.ofRows
private theorem box12112_2_gram372_left_eq : splitChild? row12112Orientation.signs box12112_2_gram372_run0 0 0 2 3 (48146091597257) false = box12112_2_gram372_left := by decide +kernel

private def box12112_2_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram372_run0 0 0 2 3 (48146091597257) true).map Grid.toRows)
private def box12112_2_gram372_right : Option (Grid 12) := box12112_2_gram372_rightRows.map Grid.ofRows
private theorem box12112_2_gram372_right_eq : splitChild? row12112Orientation.signs box12112_2_gram372_run0 0 0 2 3 (48146091597257) true = box12112_2_gram372_right := by decide +kernel

private def box12112_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram372_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_2_gram373_run0 : Option (Grid 12) := box12112_2_gram373_run0Rows.map Grid.ofRows
private theorem box12112_2_gram373_run0_eq : (box12112_2_gram372_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_2_gram373_run0 := by decide +kernel

private theorem box12112_2_gram373_run : box12112_2_gram372_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_2_gram373_run0 :=
  box12112_2_gram373_run0_eq

def box12112_2_gram373 : Tree 12 := .close 2 0x63526532
private theorem box12112_2_gram373_checked : box12112_2_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram373_run (by decide +kernel)

private def box12112_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram372_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_2_gram374_run0 : Option (Grid 12) := box12112_2_gram374_run0Rows.map Grid.ofRows
private theorem box12112_2_gram374_run0_eq : (box12112_2_gram372_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_2_gram374_run0 := by decide +kernel

private theorem box12112_2_gram374_run : box12112_2_gram372_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_2_gram374_run0 :=
  box12112_2_gram374_run0_eq

def box12112_2_gram374 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_2_gram374_checked : box12112_2_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram374_run (by decide +kernel)

def box12112_2_gram372 : Tree 12 := .split 1 0x6582 2 3 (48146091597257) box12112_2_gram373 box12112_2_gram374
private theorem box12112_2_gram372_checked : box12112_2_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram372_run box12112_2_gram372_left_eq box12112_2_gram372_right_eq box12112_2_gram373_checked box12112_2_gram374_checked

def box12112_2_gram364 : Tree 12 := .split 2 0x61308673 2 8 (-62096059921958) box12112_2_gram365 box12112_2_gram372
private theorem box12112_2_gram364_checked : box12112_2_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram348_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram364_run box12112_2_gram364_left_eq box12112_2_gram364_right_eq box12112_2_gram365_checked box12112_2_gram372_checked

def box12112_2_gram348 : Tree 12 := .split 0 0x0 3 6 (58779072844155) box12112_2_gram349 box12112_2_gram364
private theorem box12112_2_gram348_checked : box12112_2_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram348_run box12112_2_gram348_left_eq box12112_2_gram348_right_eq box12112_2_gram349_checked box12112_2_gram364_checked

private def box12112_2_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram347_right.bind (run row12112Orientation.signs 20 0x51323210516286526532613221303210213032102130321021303210213061203210425360322130))).map Grid.toRows)
private def box12112_2_gram375_run0 : Option (Grid 12) := box12112_2_gram375_run0Rows.map Grid.ofRows
private theorem box12112_2_gram375_run0_eq : (box12112_2_gram347_right.bind (run row12112Orientation.signs 20 0x51323210516286526532613221303210213032102130321021303210213061203210425360322130)) = box12112_2_gram375_run0 := by decide +kernel

private theorem box12112_2_gram375_run : box12112_2_gram347_right.bind (run row12112Orientation.signs 20 0x51323210516286526532613221303210213032102130321021303210213061203210425360322130) = box12112_2_gram375_run0 :=
  box12112_2_gram375_run0_eq

private def box12112_2_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram375_run0 0 0 3 6 (58779072844155) false).map Grid.toRows)
private def box12112_2_gram375_left : Option (Grid 12) := box12112_2_gram375_leftRows.map Grid.ofRows
private theorem box12112_2_gram375_left_eq : splitChild? row12112Orientation.signs box12112_2_gram375_run0 0 0 3 6 (58779072844155) false = box12112_2_gram375_left := by decide +kernel

private def box12112_2_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram375_run0 0 0 3 6 (58779072844155) true).map Grid.toRows)
private def box12112_2_gram375_right : Option (Grid 12) := box12112_2_gram375_rightRows.map Grid.ofRows
private theorem box12112_2_gram375_right_eq : splitChild? row12112Orientation.signs box12112_2_gram375_run0 0 0 3 6 (58779072844155) true = box12112_2_gram375_right := by decide +kernel

private theorem box12112_2_gram376_run : box12112_2_gram375_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram375_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram375_left

private def box12112_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram375_left 0 0 2 8 (-62096059921958) false).map Grid.toRows)
private def box12112_2_gram376_left : Option (Grid 12) := box12112_2_gram376_leftRows.map Grid.ofRows
private theorem box12112_2_gram376_left_eq : splitChild? row12112Orientation.signs box12112_2_gram375_left 0 0 2 8 (-62096059921958) false = box12112_2_gram376_left := by decide +kernel

private def box12112_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram375_left 0 0 2 8 (-62096059921958) true).map Grid.toRows)
private def box12112_2_gram376_right : Option (Grid 12) := box12112_2_gram376_rightRows.map Grid.ofRows
private theorem box12112_2_gram376_right_eq : splitChild? row12112Orientation.signs box12112_2_gram375_left 0 0 2 8 (-62096059921958) true = box12112_2_gram376_right := by decide +kernel

private def box12112_2_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram376_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_2_gram377_run0 : Option (Grid 12) := box12112_2_gram377_run0Rows.map Grid.ofRows
private theorem box12112_2_gram377_run0_eq : (box12112_2_gram376_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_2_gram377_run0 := by decide +kernel

private theorem box12112_2_gram377_run : box12112_2_gram376_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_2_gram377_run0 :=
  box12112_2_gram377_run0_eq

private def box12112_2_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram377_run0 0 0 3 6 (34518578818362) false).map Grid.toRows)
private def box12112_2_gram377_left : Option (Grid 12) := box12112_2_gram377_leftRows.map Grid.ofRows
private theorem box12112_2_gram377_left_eq : splitChild? row12112Orientation.signs box12112_2_gram377_run0 0 0 3 6 (34518578818362) false = box12112_2_gram377_left := by decide +kernel

private def box12112_2_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram377_run0 0 0 3 6 (34518578818362) true).map Grid.toRows)
private def box12112_2_gram377_right : Option (Grid 12) := box12112_2_gram377_rightRows.map Grid.ofRows
private theorem box12112_2_gram377_right_eq : splitChild? row12112Orientation.signs box12112_2_gram377_run0 0 0 3 6 (34518578818362) true = box12112_2_gram377_right := by decide +kernel

private def box12112_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram377_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032))).map Grid.toRows)
private def box12112_2_gram378_run0 : Option (Grid 12) := box12112_2_gram378_run0Rows.map Grid.ofRows
private theorem box12112_2_gram378_run0_eq : (box12112_2_gram377_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032)) = box12112_2_gram378_run0 := by decide +kernel

private theorem box12112_2_gram378_run : box12112_2_gram377_left.bind (run row12112Orientation.signs 11 0x8690907190217063768391639362b162906261326032) = box12112_2_gram378_run0 :=
  box12112_2_gram378_run0_eq

private def box12112_2_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram378_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram378_left : Option (Grid 12) := box12112_2_gram378_leftRows.map Grid.ofRows
private theorem box12112_2_gram378_left_eq : splitChild? row12112Orientation.signs box12112_2_gram378_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram378_left := by decide +kernel

private def box12112_2_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram378_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram378_right : Option (Grid 12) := box12112_2_gram378_rightRows.map Grid.ofRows
private theorem box12112_2_gram378_right_eq : splitChild? row12112Orientation.signs box12112_2_gram378_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram378_right := by decide +kernel

private def box12112_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram378_left.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_2_gram379_run0 : Option (Grid 12) := box12112_2_gram379_run0Rows.map Grid.ofRows
private theorem box12112_2_gram379_run0_eq : (box12112_2_gram378_left.bind (run row12112Orientation.signs 1 0x8132)) = box12112_2_gram379_run0 := by decide +kernel

private theorem box12112_2_gram379_run : box12112_2_gram378_left.bind (run row12112Orientation.signs 1 0x8132) = box12112_2_gram379_run0 :=
  box12112_2_gram379_run0_eq

private def box12112_2_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram379_run0 0 0 3 6 (22388331805466) false).map Grid.toRows)
private def box12112_2_gram379_left : Option (Grid 12) := box12112_2_gram379_leftRows.map Grid.ofRows
private theorem box12112_2_gram379_left_eq : splitChild? row12112Orientation.signs box12112_2_gram379_run0 0 0 3 6 (22388331805466) false = box12112_2_gram379_left := by decide +kernel

private def box12112_2_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram379_run0 0 0 3 6 (22388331805466) true).map Grid.toRows)
private def box12112_2_gram379_right : Option (Grid 12) := box12112_2_gram379_rightRows.map Grid.ofRows
private theorem box12112_2_gram379_right_eq : splitChild? row12112Orientation.signs box12112_2_gram379_run0 0 0 3 6 (22388331805466) true = box12112_2_gram379_right := by decide +kernel

private def box12112_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram379_left.bind (run row12112Orientation.signs 32 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b372936292719071869064809183b26390638063b37293627132703292718690728372638063907186907683806370639071869076839183b263906370639362653261326032))).map Grid.toRows)
private def box12112_2_gram380_run0 : Option (Grid 12) := box12112_2_gram380_run0Rows.map Grid.ofRows
private theorem box12112_2_gram380_run0_eq : (box12112_2_gram379_left.bind (run row12112Orientation.signs 32 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b372936292719071869064809183b26390638063b37293627132703292718690728372638063907186907683806370639071869076839183b263906370639362653261326032)) = box12112_2_gram380_run0 := by decide +kernel

private def box12112_2_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram380_run0.bind (run row12112Orientation.signs 31 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b37293629271))).map Grid.toRows)
private def box12112_2_gram380_run32 : Option (Grid 12) := box12112_2_gram380_run32Rows.map Grid.ofRows
private theorem box12112_2_gram380_run32_eq : (box12112_2_gram380_run0.bind (run row12112Orientation.signs 31 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b37293629271)) = box12112_2_gram380_run32 := by decide +kernel

private theorem box12112_2_gram380_run : box12112_2_gram379_left.bind (run row12112Orientation.signs 63 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b372936292719071869064809183b26390638063b37293627132703292718690728372638063907186907683806370639071869076839183b263906370639362653261326032) = box12112_2_gram380_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b372936292719071869064809183b26390638063b37293627132703292718690728372638063907186907683806370639071869076839183b263906370639362653261326032 box12112_2_gram380_run0_eq (box12112_2_gram380_run32_eq)

def box12112_2_gram380 : Tree 12 := .close 63 0x21b7b1a57183b563b26372638163658251828690b3875386a19461947683b873b863816380636582b3729162869064806194b26390638063b372936292719071869064809183b26390638063b37293627132703292718690728372638063907186907683806370639071869076839183b263906370639362653261326032
private theorem box12112_2_gram380_checked : box12112_2_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram380_run (by decide +kernel)

private def box12112_2_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram379_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372b172653292719071869064805386b2638063b372713286907283b263726380638690b37676838063907186907063907176839183706393629062653261326032))).map Grid.toRows)
private def box12112_2_gram381_run0 : Option (Grid 12) := box12112_2_gram381_run0Rows.map Grid.ofRows
private theorem box12112_2_gram381_run0_eq : (box12112_2_gram379_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372b172653292719071869064805386b2638063b372713286907283b263726380638690b37676838063907186907063907176839183706393629062653261326032)) = box12112_2_gram381_run0 := by decide +kernel

private def box12112_2_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram381_run0.bind (run row12112Orientation.signs 30 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372))).map Grid.toRows)
private def box12112_2_gram381_run32 : Option (Grid 12) := box12112_2_gram381_run32Rows.map Grid.ofRows
private theorem box12112_2_gram381_run32_eq : (box12112_2_gram381_run0.bind (run row12112Orientation.signs 30 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372)) = box12112_2_gram381_run32 := by decide +kernel

private theorem box12112_2_gram381_run : box12112_2_gram379_right.bind (run row12112Orientation.signs 62 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372b172653292719071869064805386b2638063b372713286907283b263726380638690b37676838063907186907063907176839183706393629062653261326032) = box12112_2_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372b172653292719071869064805386b2638063b372713286907283b263726380638690b37676838063907186907063907176839183706393629062653261326032 box12112_2_gram381_run0_eq (box12112_2_gram381_run32_eq)

def box12112_2_gram381 : Tree 12 := .close 62 0x21b7b1a5a194b563916265325132b321b3875386b1a5a1946194b873b863b563b26391626532513286906480b38753866194b873b86380639082b372b172653292719071869064805386b2638063b372713286907283b263726380638690b37676838063907186907063907176839183706393629062653261326032
private theorem box12112_2_gram381_checked : box12112_2_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram381_run (by decide +kernel)

def box12112_2_gram379 : Tree 12 := .split 1 0x8132 3 6 (22388331805466) box12112_2_gram380 box12112_2_gram381
private theorem box12112_2_gram379_checked : box12112_2_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram379_run box12112_2_gram379_left_eq box12112_2_gram379_right_eq box12112_2_gram380_checked box12112_2_gram381_checked

private def box12112_2_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram378_right.bind (run row12112Orientation.signs 9 0x918491628461619464808063918286328132))).map Grid.toRows)
private def box12112_2_gram382_run0 : Option (Grid 12) := box12112_2_gram382_run0Rows.map Grid.ofRows
private theorem box12112_2_gram382_run0_eq : (box12112_2_gram378_right.bind (run row12112Orientation.signs 9 0x918491628461619464808063918286328132)) = box12112_2_gram382_run0 := by decide +kernel

private theorem box12112_2_gram382_run : box12112_2_gram378_right.bind (run row12112Orientation.signs 9 0x918491628461619464808063918286328132) = box12112_2_gram382_run0 :=
  box12112_2_gram382_run0_eq

def box12112_2_gram382 : Tree 12 := .close 9 0x918491628461619464808063918286328132
private theorem box12112_2_gram382_checked : box12112_2_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram382_run (by decide +kernel)

def box12112_2_gram378 : Tree 12 := .split 11 0x8690907190217063768391639362b162906261326032 2 8 (-85803722768117) box12112_2_gram379 box12112_2_gram382
private theorem box12112_2_gram378_checked : box12112_2_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram378_run box12112_2_gram378_left_eq box12112_2_gram378_right_eq box12112_2_gram379_checked box12112_2_gram382_checked

private def box12112_2_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram377_right.bind (run row12112Orientation.signs 11 0x8690907170639021768391639362b162906261326032))).map Grid.toRows)
private def box12112_2_gram383_run0 : Option (Grid 12) := box12112_2_gram383_run0Rows.map Grid.ofRows
private theorem box12112_2_gram383_run0_eq : (box12112_2_gram377_right.bind (run row12112Orientation.signs 11 0x8690907170639021768391639362b162906261326032)) = box12112_2_gram383_run0 := by decide +kernel

private theorem box12112_2_gram383_run : box12112_2_gram377_right.bind (run row12112Orientation.signs 11 0x8690907170639021768391639362b162906261326032) = box12112_2_gram383_run0 :=
  box12112_2_gram383_run0_eq

private def box12112_2_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram383_run0 0 0 2 8 (-85803722768117) false).map Grid.toRows)
private def box12112_2_gram383_left : Option (Grid 12) := box12112_2_gram383_leftRows.map Grid.ofRows
private theorem box12112_2_gram383_left_eq : splitChild? row12112Orientation.signs box12112_2_gram383_run0 0 0 2 8 (-85803722768117) false = box12112_2_gram383_left := by decide +kernel

private def box12112_2_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram383_run0 0 0 2 8 (-85803722768117) true).map Grid.toRows)
private def box12112_2_gram383_right : Option (Grid 12) := box12112_2_gram383_rightRows.map Grid.ofRows
private theorem box12112_2_gram383_right_eq : splitChild? row12112Orientation.signs box12112_2_gram383_run0 0 0 2 8 (-85803722768117) true = box12112_2_gram383_right := by decide +kernel

private def box12112_2_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram383_left.bind (run row12112Orientation.signs 3 0x421092717283))).map Grid.toRows)
private def box12112_2_gram384_run0 : Option (Grid 12) := box12112_2_gram384_run0Rows.map Grid.ofRows
private theorem box12112_2_gram384_run0_eq : (box12112_2_gram383_left.bind (run row12112Orientation.signs 3 0x421092717283)) = box12112_2_gram384_run0 := by decide +kernel

private theorem box12112_2_gram384_run : box12112_2_gram383_left.bind (run row12112Orientation.signs 3 0x421092717283) = box12112_2_gram384_run0 :=
  box12112_2_gram384_run0_eq

private def box12112_2_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram384_run0 0 0 3 6 (46648825831258) false).map Grid.toRows)
private def box12112_2_gram384_left : Option (Grid 12) := box12112_2_gram384_leftRows.map Grid.ofRows
private theorem box12112_2_gram384_left_eq : splitChild? row12112Orientation.signs box12112_2_gram384_run0 0 0 3 6 (46648825831258) false = box12112_2_gram384_left := by decide +kernel

private def box12112_2_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram384_run0 0 0 3 6 (46648825831258) true).map Grid.toRows)
private def box12112_2_gram384_right : Option (Grid 12) := box12112_2_gram384_rightRows.map Grid.ofRows
private theorem box12112_2_gram384_right_eq : splitChild? row12112Orientation.signs box12112_2_gram384_run0 0 0 3 6 (46648825831258) true = box12112_2_gram384_right := by decide +kernel

private def box12112_2_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram384_left.bind (run row12112Orientation.signs 32 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b37271324031869064807283b263726380634391907140318690b3767683806370639362863243919271907186907683726380637063936291629062653261326032))).map Grid.toRows)
private def box12112_2_gram385_run0 : Option (Grid 12) := box12112_2_gram385_run0Rows.map Grid.ofRows
private theorem box12112_2_gram385_run0_eq : (box12112_2_gram384_left.bind (run row12112Orientation.signs 32 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b37271324031869064807283b263726380634391907140318690b3767683806370639362863243919271907186907683726380637063936291629062653261326032)) = box12112_2_gram385_run0 := by decide +kernel

private def box12112_2_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram385_run0.bind (run row12112Orientation.signs 29 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b372))).map Grid.toRows)
private def box12112_2_gram385_run32 : Option (Grid 12) := box12112_2_gram385_run32Rows.map Grid.ofRows
private theorem box12112_2_gram385_run32_eq : (box12112_2_gram385_run0.bind (run row12112Orientation.signs 29 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b372)) = box12112_2_gram385_run32 := by decide +kernel

private theorem box12112_2_gram385_run : box12112_2_gram384_left.bind (run row12112Orientation.signs 61 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b37271324031869064807283b263726380634391907140318690b3767683806370639362863243919271907186907683726380637063936291629062653261326032) = box12112_2_gram385_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b37271324031869064807283b263726380634391907140318690b3767683806370639362863243919271907186907683726380637063936291629062653261326032 box12112_2_gram385_run0_eq (box12112_2_gram385_run32_eq)

def box12112_2_gram385 : Tree 12 := .close 61 0xb1a551a4a194b563a982b372b172a1525132a2b154619261a251b3215386b1a5a1946194b563b263b372b1729162869064806194b2638063b37271324031869064807283b263726380634391907140318690b3767683806370639362863243919271907186907683726380637063936291629062653261326032
private theorem box12112_2_gram385_checked : box12112_2_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram385_run (by decide +kernel)

private def box12112_2_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram384_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132))).map Grid.toRows)
private def box12112_2_gram386_run0 : Option (Grid 12) := box12112_2_gram386_run0Rows.map Grid.ofRows
private theorem box12112_2_gram386_run0_eq : (box12112_2_gram384_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132)) = box12112_2_gram386_run0 := by decide +kernel

private theorem box12112_2_gram386_run : box12112_2_gram384_right.bind (run row12112Orientation.signs 11 0x61946430403143214253439154619362916265326132) = box12112_2_gram386_run0 :=
  box12112_2_gram386_run0_eq

def box12112_2_gram386 : Tree 12 := .close 11 0x61946430403143214253439154619362916265326132
private theorem box12112_2_gram386_checked : box12112_2_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram386_run (by decide +kernel)

def box12112_2_gram384 : Tree 12 := .split 3 0x421092717283 3 6 (46648825831258) box12112_2_gram385 box12112_2_gram386
private theorem box12112_2_gram384_checked : box12112_2_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram384_run box12112_2_gram384_left_eq box12112_2_gram384_right_eq box12112_2_gram385_checked box12112_2_gram386_checked

private def box12112_2_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram383_right.bind (run row12112Orientation.signs 17 0x61546483548384536532438184615461538661838163658263826182518286328132))).map Grid.toRows)
private def box12112_2_gram387_run0 : Option (Grid 12) := box12112_2_gram387_run0Rows.map Grid.ofRows
private theorem box12112_2_gram387_run0_eq : (box12112_2_gram383_right.bind (run row12112Orientation.signs 17 0x61546483548384536532438184615461538661838163658263826182518286328132)) = box12112_2_gram387_run0 := by decide +kernel

private theorem box12112_2_gram387_run : box12112_2_gram383_right.bind (run row12112Orientation.signs 17 0x61546483548384536532438184615461538661838163658263826182518286328132) = box12112_2_gram387_run0 :=
  box12112_2_gram387_run0_eq

def box12112_2_gram387 : Tree 12 := .close 17 0x61546483548384536532438184615461538661838163658263826182518286328132
private theorem box12112_2_gram387_checked : box12112_2_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram387_run (by decide +kernel)

def box12112_2_gram383 : Tree 12 := .split 11 0x8690907170639021768391639362b162906261326032 2 8 (-85803722768117) box12112_2_gram384 box12112_2_gram387
private theorem box12112_2_gram383_checked : box12112_2_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram383_run box12112_2_gram383_left_eq box12112_2_gram383_right_eq box12112_2_gram384_checked box12112_2_gram387_checked

def box12112_2_gram377 : Tree 12 := .split 2 0x92717283 3 6 (34518578818362) box12112_2_gram378 box12112_2_gram383
private theorem box12112_2_gram377_checked : box12112_2_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram377_run box12112_2_gram377_left_eq box12112_2_gram377_right_eq box12112_2_gram378_checked box12112_2_gram383_checked

private def box12112_2_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram376_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_2_gram388_run0 : Option (Grid 12) := box12112_2_gram388_run0Rows.map Grid.ofRows
private theorem box12112_2_gram388_run0_eq : (box12112_2_gram376_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_2_gram388_run0 := by decide +kernel

private theorem box12112_2_gram388_run : box12112_2_gram376_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_2_gram388_run0 :=
  box12112_2_gram388_run0_eq

def box12112_2_gram388 : Tree 12 := .close 2 0x86528632
private theorem box12112_2_gram388_checked : box12112_2_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram388_run (by decide +kernel)

def box12112_2_gram376 : Tree 12 := .split 0 0x0 2 8 (-62096059921958) box12112_2_gram377 box12112_2_gram388
private theorem box12112_2_gram376_checked : box12112_2_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram376_run box12112_2_gram376_left_eq box12112_2_gram376_right_eq box12112_2_gram377_checked box12112_2_gram388_checked

private def box12112_2_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram375_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032))).map Grid.toRows)
private def box12112_2_gram389_run0 : Option (Grid 12) := box12112_2_gram389_run0Rows.map Grid.ofRows
private theorem box12112_2_gram389_run0_eq : (box12112_2_gram375_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032)) = box12112_2_gram389_run0 := by decide +kernel

private theorem box12112_2_gram389_run : box12112_2_gram375_right.bind (run row12112Orientation.signs 12 0x916291709021906292718265726370638652653261326032) = box12112_2_gram389_run0 :=
  box12112_2_gram389_run0_eq

private def box12112_2_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram389_run0 0 0 2 8 (-73522211724175) false).map Grid.toRows)
private def box12112_2_gram389_left : Option (Grid 12) := box12112_2_gram389_leftRows.map Grid.ofRows
private theorem box12112_2_gram389_left_eq : splitChild? row12112Orientation.signs box12112_2_gram389_run0 0 0 2 8 (-73522211724175) false = box12112_2_gram389_left := by decide +kernel

private def box12112_2_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram389_run0 0 0 2 8 (-73522211724175) true).map Grid.toRows)
private def box12112_2_gram389_right : Option (Grid 12) := box12112_2_gram389_rightRows.map Grid.ofRows
private theorem box12112_2_gram389_right_eq : splitChild? row12112Orientation.signs box12112_2_gram389_run0 0 0 2 8 (-73522211724175) true = box12112_2_gram389_right := by decide +kernel

private def box12112_2_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram389_left.bind (run row12112Orientation.signs 5 0x42104031439193629271))).map Grid.toRows)
private def box12112_2_gram390_run0 : Option (Grid 12) := box12112_2_gram390_run0Rows.map Grid.ofRows
private theorem box12112_2_gram390_run0_eq : (box12112_2_gram389_left.bind (run row12112Orientation.signs 5 0x42104031439193629271)) = box12112_2_gram390_run0 := by decide +kernel

private theorem box12112_2_gram390_run : box12112_2_gram389_left.bind (run row12112Orientation.signs 5 0x42104031439193629271) = box12112_2_gram390_run0 :=
  box12112_2_gram390_run0_eq

private def box12112_2_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram390_run0 0 0 3 6 (83039566869948) false).map Grid.toRows)
private def box12112_2_gram390_left : Option (Grid 12) := box12112_2_gram390_leftRows.map Grid.ofRows
private theorem box12112_2_gram390_left_eq : splitChild? row12112Orientation.signs box12112_2_gram390_run0 0 0 3 6 (83039566869948) false = box12112_2_gram390_left := by decide +kernel

private def box12112_2_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram390_run0 0 0 3 6 (83039566869948) true).map Grid.toRows)
private def box12112_2_gram390_right : Option (Grid 12) := box12112_2_gram390_rightRows.map Grid.ofRows
private theorem box12112_2_gram390_right_eq : splitChild? row12112Orientation.signs box12112_2_gram390_run0 0 0 3 6 (83039566869948) true = box12112_2_gram390_right := by decide +kernel

private def box12112_2_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram390_left.bind (run row12112Orientation.signs 25 0x8142843281324261326164214321423042964096619484536430907140314321706342534391546193629162653261326032))).map Grid.toRows)
private def box12112_2_gram391_run0 : Option (Grid 12) := box12112_2_gram391_run0Rows.map Grid.ofRows
private theorem box12112_2_gram391_run0_eq : (box12112_2_gram390_left.bind (run row12112Orientation.signs 25 0x8142843281324261326164214321423042964096619484536430907140314321706342534391546193629162653261326032)) = box12112_2_gram391_run0 := by decide +kernel

private theorem box12112_2_gram391_run : box12112_2_gram390_left.bind (run row12112Orientation.signs 25 0x8142843281324261326164214321423042964096619484536430907140314321706342534391546193629162653261326032) = box12112_2_gram391_run0 :=
  box12112_2_gram391_run0_eq

def box12112_2_gram391 : Tree 12 := .close 25 0x8142843281324261326164214321423042964096619484536430907140314321706342534391546193629162653261326032
private theorem box12112_2_gram391_checked : box12112_2_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram391_run (by decide +kernel)

private def box12112_2_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram390_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b172b342b43264324031432142304296b263b3724031432164304210b263b3724031432172807285b26343917521b12072857263b06370639362916261326032))).map Grid.toRows)
private def box12112_2_gram392_run0 : Option (Grid 12) := box12112_2_gram392_run0Rows.map Grid.ofRows
private theorem box12112_2_gram392_run0_eq : (box12112_2_gram390_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b172b342b43264324031432142304296b263b3724031432164304210b263b3724031432172807285b26343917521b12072857263b06370639362916261326032)) = box12112_2_gram392_run0 := by decide +kernel

private def box12112_2_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram392_run0.bind (run row12112Orientation.signs 5 0xb241b4214230b2634263))).map Grid.toRows)
private def box12112_2_gram392_run32 : Option (Grid 12) := box12112_2_gram392_run32Rows.map Grid.ofRows
private theorem box12112_2_gram392_run32_eq : (box12112_2_gram392_run0.bind (run row12112Orientation.signs 5 0xb241b4214230b2634263)) = box12112_2_gram392_run32 := by decide +kernel

private theorem box12112_2_gram392_run : box12112_2_gram390_right.bind (run row12112Orientation.signs 37 0xb241b4214230b2634263b172b342b43264324031432142304296b263b3724031432164304210b263b3724031432172807285b26343917521b12072857263b06370639362916261326032) = box12112_2_gram392_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb241b4214230b2634263b172b342b43264324031432142304296b263b3724031432164304210b263b3724031432172807285b26343917521b12072857263b06370639362916261326032 box12112_2_gram392_run0_eq (box12112_2_gram392_run32_eq)

def box12112_2_gram392 : Tree 12 := .close 37 0xb241b4214230b2634263b172b342b43264324031432142304296b263b3724031432164304210b263b3724031432172807285b26343917521b12072857263b06370639362916261326032
private theorem box12112_2_gram392_checked : box12112_2_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram392_run (by decide +kernel)

def box12112_2_gram390 : Tree 12 := .split 5 0x42104031439193629271 3 6 (83039566869948) box12112_2_gram391 box12112_2_gram392
private theorem box12112_2_gram390_checked : box12112_2_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram389_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram390_run box12112_2_gram390_left_eq box12112_2_gram390_right_eq box12112_2_gram391_checked box12112_2_gram392_checked

private def box12112_2_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram389_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_2_gram393_run0 : Option (Grid 12) := box12112_2_gram393_run0Rows.map Grid.ofRows
private theorem box12112_2_gram393_run0_eq : (box12112_2_gram389_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_2_gram393_run0 := by decide +kernel

private theorem box12112_2_gram393_run : box12112_2_gram389_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_2_gram393_run0 :=
  box12112_2_gram393_run0_eq

def box12112_2_gram393 : Tree 12 := .close 2 0x86328620
private theorem box12112_2_gram393_checked : box12112_2_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram393_run (by decide +kernel)

def box12112_2_gram389 : Tree 12 := .split 12 0x916291709021906292718265726370638652653261326032 2 8 (-73522211724175) box12112_2_gram390 box12112_2_gram393
private theorem box12112_2_gram389_checked : box12112_2_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram389_run box12112_2_gram389_left_eq box12112_2_gram389_right_eq box12112_2_gram390_checked box12112_2_gram393_checked

def box12112_2_gram375 : Tree 12 := .split 20 0x51323210516286526532613221303210213032102130321021303210213061203210425360322130 3 6 (58779072844155) box12112_2_gram376 box12112_2_gram389
private theorem box12112_2_gram375_checked : box12112_2_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram375_run box12112_2_gram375_left_eq box12112_2_gram375_right_eq box12112_2_gram376_checked box12112_2_gram389_checked

def box12112_2_gram347 : Tree 12 := .split 0 0x0 2 3 (81611448964875) box12112_2_gram348 box12112_2_gram375
theorem box12112_2_gram347_checked : box12112_2_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram347_run box12112_2_gram347_left_eq box12112_2_gram347_right_eq box12112_2_gram348_checked box12112_2_gram375_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

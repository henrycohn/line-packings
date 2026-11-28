module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram705_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_21_gram713_run0 : Option (Grid 12) := box12112_21_gram713_run0Rows.map Grid.ofRows
private theorem box12112_21_gram713_run0_eq : (box12112_21_gram705_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_21_gram713_run0 := by decide +kernel

private theorem box12112_21_gram713_run : box12112_21_gram705_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_21_gram713_run0 :=
  box12112_21_gram713_run0_eq

private def box12112_21_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram713_run0 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram713_left : Option (Grid 12) := box12112_21_gram713_leftRows.map Grid.ofRows
private theorem box12112_21_gram713_left_eq : splitChild? row12112Orientation.signs box12112_21_gram713_run0 0 0 3 6 (89197175071735) false = box12112_21_gram713_left := by decide +kernel

private def box12112_21_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram713_run0 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram713_right : Option (Grid 12) := box12112_21_gram713_rightRows.map Grid.ofRows
private theorem box12112_21_gram713_right_eq : splitChild? row12112Orientation.signs box12112_21_gram713_run0 0 0 3 6 (89197175071735) true = box12112_21_gram713_right := by decide +kernel

private def box12112_21_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram713_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_21_gram714_run0 : Option (Grid 12) := box12112_21_gram714_run0Rows.map Grid.ofRows
private theorem box12112_21_gram714_run0_eq : (box12112_21_gram713_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_21_gram714_run0 := by decide +kernel

private theorem box12112_21_gram714_run : box12112_21_gram713_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_21_gram714_run0 :=
  box12112_21_gram714_run0_eq

private def box12112_21_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram714_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram714_left : Option (Grid 12) := box12112_21_gram714_leftRows.map Grid.ofRows
private theorem box12112_21_gram714_left_eq : splitChild? row12112Orientation.signs box12112_21_gram714_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram714_left := by decide +kernel

private def box12112_21_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram714_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram714_right : Option (Grid 12) := box12112_21_gram714_rightRows.map Grid.ofRows
private theorem box12112_21_gram714_right_eq : splitChild? row12112Orientation.signs box12112_21_gram714_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram714_right := by decide +kernel

private def box12112_21_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram714_left.bind (run row12112Orientation.signs 3 0xb162b263a285))).map Grid.toRows)
private def box12112_21_gram715_run0 : Option (Grid 12) := box12112_21_gram715_run0Rows.map Grid.ofRows
private theorem box12112_21_gram715_run0_eq : (box12112_21_gram714_left.bind (run row12112Orientation.signs 3 0xb162b263a285)) = box12112_21_gram715_run0 := by decide +kernel

private theorem box12112_21_gram715_run : box12112_21_gram714_left.bind (run row12112Orientation.signs 3 0xb162b263a285) = box12112_21_gram715_run0 :=
  box12112_21_gram715_run0_eq

private def box12112_21_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram715_run0 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram715_left : Option (Grid 12) := box12112_21_gram715_leftRows.map Grid.ofRows
private theorem box12112_21_gram715_left_eq : splitChild? row12112Orientation.signs box12112_21_gram715_run0 0 0 2 3 (64579533259247) false = box12112_21_gram715_left := by decide +kernel

private def box12112_21_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram715_run0 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram715_right : Option (Grid 12) := box12112_21_gram715_rightRows.map Grid.ofRows
private theorem box12112_21_gram715_right_eq : splitChild? row12112Orientation.signs box12112_21_gram715_run0 0 0 2 3 (64579533259247) true = box12112_21_gram715_right := by decide +kernel

private def box12112_21_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram715_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b3727285b263b3727521728592717521728371838152813251322130))).map Grid.toRows)
private def box12112_21_gram716_run0 : Option (Grid 12) := box12112_21_gram716_run0Rows.map Grid.ofRows
private theorem box12112_21_gram716_run0_eq : (box12112_21_gram715_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b3727285b263b3727521728592717521728371838152813251322130)) = box12112_21_gram716_run0 := by decide +kernel

private theorem box12112_21_gram716_run : box12112_21_gram715_left.bind (run row12112Orientation.signs 20 0xb263b372b362b263b372b263b3727285b263b3727521728592717521728371838152813251322130) = box12112_21_gram716_run0 :=
  box12112_21_gram716_run0_eq

private def box12112_21_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram716_run0 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram716_left : Option (Grid 12) := box12112_21_gram716_leftRows.map Grid.ofRows
private theorem box12112_21_gram716_left_eq : splitChild? row12112Orientation.signs box12112_21_gram716_run0 0 0 3 6 (77331724767431) false = box12112_21_gram716_left := by decide +kernel

private def box12112_21_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram716_run0 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram716_right : Option (Grid 12) := box12112_21_gram716_rightRows.map Grid.ofRows
private theorem box12112_21_gram716_right_eq : splitChild? row12112Orientation.signs box12112_21_gram716_run0 0 0 3 6 (77331724767431) true = box12112_21_gram716_right := by decide +kernel

private def box12112_21_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram716_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362b263b372b362b13272857563b26376b2b372b362a194b263b372b362916265326132))).map Grid.toRows)
private def box12112_21_gram717_run0 : Option (Grid 12) := box12112_21_gram717_run0Rows.map Grid.ofRows
private theorem box12112_21_gram717_run0_eq : (box12112_21_gram716_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362b263b372b362b13272857563b26376b2b372b362a194b263b372b362916265326132)) = box12112_21_gram717_run0 := by decide +kernel

private def box12112_21_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram717_run0.bind (run row12112Orientation.signs 20 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132))).map Grid.toRows)
private def box12112_21_gram717_run32 : Option (Grid 12) := box12112_21_gram717_run32Rows.map Grid.ofRows
private theorem box12112_21_gram717_run32_eq : (box12112_21_gram717_run0.bind (run row12112Orientation.signs 20 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132)) = box12112_21_gram717_run32 := by decide +kernel

private theorem box12112_21_gram717_run : box12112_21_gram716_left.bind (run row12112Orientation.signs 52 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362b263b372b362b13272857563b26376b2b372b362a194b263b372b362916265326132) = box12112_21_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362b263b372b362b13272857563b26376b2b372b362a194b263b372b362916265326132 box12112_21_gram717_run0_eq (box12112_21_gram717_run32_eq)

def box12112_21_gram717 : Tree 12 := .close 52 0x51a4a1b2a152a2b15461a25151bab1a551baa152a2b1a152b132a2b1b1a5b563b263b372a152b132a2b1b263b372b362a152b132a2b1b1a57285b5637563b26376b2b372b362b263b372b362b13272857563b26376b2b372b362a194b263b372b362916265326132
private theorem box12112_21_gram717_checked : box12112_21_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram716_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram717_run (by decide +kernel)

private def box12112_21_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram716_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285b5a375837183b563b263b372b362a35281526532a2b1a251a321532151baa3b8b1a57285b5637563b26376b2b372b362a152b132a2b8a8b5a194b873b563b263b372b362916265326132))).map Grid.toRows)
private def box12112_21_gram718_run0 : Option (Grid 12) := box12112_21_gram718_run0Rows.map Grid.ofRows
private theorem box12112_21_gram718_run0_eq : (box12112_21_gram716_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285b5a375837183b563b263b372b362a35281526532a2b1a251a321532151baa3b8b1a57285b5637563b26376b2b372b362a152b132a2b8a8b5a194b873b563b263b372b362916265326132)) = box12112_21_gram718_run0 := by decide +kernel

private def box12112_21_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram718_run0.bind (run row12112Orientation.signs 8 0x21b7b1a57285b5a375837183b563b263))).map Grid.toRows)
private def box12112_21_gram718_run32 : Option (Grid 12) := box12112_21_gram718_run32Rows.map Grid.ofRows
private theorem box12112_21_gram718_run32_eq : (box12112_21_gram718_run0.bind (run row12112Orientation.signs 8 0x21b7b1a57285b5a375837183b563b263)) = box12112_21_gram718_run32 := by decide +kernel

private theorem box12112_21_gram718_run : box12112_21_gram716_right.bind (run row12112Orientation.signs 40 0x21b7b1a57285b5a375837183b563b263b372b362a35281526532a2b1a251a321532151baa3b8b1a57285b5637563b26376b2b372b362a152b132a2b8a8b5a194b873b563b263b372b362916265326132) = box12112_21_gram718_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x21b7b1a57285b5a375837183b563b263b372b362a35281526532a2b1a251a321532151baa3b8b1a57285b5637563b26376b2b372b362a152b132a2b8a8b5a194b873b563b263b372b362916265326132 box12112_21_gram718_run0_eq (box12112_21_gram718_run32_eq)

def box12112_21_gram718 : Tree 12 := .close 40 0x21b7b1a57285b5a375837183b563b263b372b362a35281526532a2b1a251a321532151baa3b8b1a57285b5637563b26376b2b372b362a152b132a2b8a8b5a194b873b563b263b372b362916265326132
private theorem box12112_21_gram718_checked : box12112_21_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram716_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram718_run (by decide +kernel)

def box12112_21_gram716 : Tree 12 := .split 20 0xb263b372b362b263b372b263b3727285b263b3727521728592717521728371838152813251322130 3 6 (77331724767431) box12112_21_gram717 box12112_21_gram718
private theorem box12112_21_gram716_checked : box12112_21_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram716_run box12112_21_gram716_left_eq box12112_21_gram716_right_eq box12112_21_gram717_checked box12112_21_gram718_checked

private def box12112_21_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram715_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram719_run0 : Option (Grid 12) := box12112_21_gram719_run0Rows.map Grid.ofRows
private theorem box12112_21_gram719_run0_eq : (box12112_21_gram715_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram719_run0 := by decide +kernel

private theorem box12112_21_gram719_run : box12112_21_gram715_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram719_run0 :=
  box12112_21_gram719_run0_eq

def box12112_21_gram719 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram719_checked : box12112_21_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram719_run (by decide +kernel)

def box12112_21_gram715 : Tree 12 := .split 3 0xb162b263a285 2 3 (64579533259247) box12112_21_gram716 box12112_21_gram719
private theorem box12112_21_gram715_checked : box12112_21_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram715_run box12112_21_gram715_left_eq box12112_21_gram715_right_eq box12112_21_gram716_checked box12112_21_gram719_checked

private theorem box12112_21_gram720_run : box12112_21_gram714_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram714_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram714_right

private def box12112_21_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram714_right 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram720_left : Option (Grid 12) := box12112_21_gram720_leftRows.map Grid.ofRows
private theorem box12112_21_gram720_left_eq : splitChild? row12112Orientation.signs box12112_21_gram714_right 0 0 2 3 (64579533259247) false = box12112_21_gram720_left := by decide +kernel

private def box12112_21_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram714_right 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram720_right : Option (Grid 12) := box12112_21_gram720_rightRows.map Grid.ofRows
private theorem box12112_21_gram720_right_eq : splitChild? row12112Orientation.signs box12112_21_gram714_right 0 0 2 3 (64579533259247) true = box12112_21_gram720_right := by decide +kernel

private def box12112_21_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram720_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130))).map Grid.toRows)
private def box12112_21_gram721_run0 : Option (Grid 12) := box12112_21_gram721_run0Rows.map Grid.ofRows
private theorem box12112_21_gram721_run0_eq : (box12112_21_gram720_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130)) = box12112_21_gram721_run0 := by decide +kernel

private theorem box12112_21_gram721_run : box12112_21_gram720_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130) = box12112_21_gram721_run0 :=
  box12112_21_gram721_run0_eq

private def box12112_21_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram721_run0 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram721_left : Option (Grid 12) := box12112_21_gram721_leftRows.map Grid.ofRows
private theorem box12112_21_gram721_left_eq : splitChild? row12112Orientation.signs box12112_21_gram721_run0 0 0 3 6 (77331724767431) false = box12112_21_gram721_left := by decide +kernel

private def box12112_21_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram721_run0 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram721_right : Option (Grid 12) := box12112_21_gram721_rightRows.map Grid.ofRows
private theorem box12112_21_gram721_right_eq : splitChild? row12112Orientation.signs box12112_21_gram721_run0 0 0 3 6 (77331724767431) true = box12112_21_gram721_right := by decide +kernel

private def box12112_21_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram721_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b36272857563b2637263b372b3627285a19476837563b2637263b372916265326132))).map Grid.toRows)
private def box12112_21_gram722_run0 : Option (Grid 12) := box12112_21_gram722_run0Rows.map Grid.ofRows
private theorem box12112_21_gram722_run0_eq : (box12112_21_gram721_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b36272857563b2637263b372b3627285a19476837563b2637263b372916265326132)) = box12112_21_gram722_run0 := by decide +kernel

private def box12112_21_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram722_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a152a2b151ba))).map Grid.toRows)
private def box12112_21_gram722_run32 : Option (Grid 12) := box12112_21_gram722_run32Rows.map Grid.ofRows
private theorem box12112_21_gram722_run32_eq : (box12112_21_gram722_run0.bind (run row12112Orientation.signs 9 0xb1a2a152a2b1a25151bab1a5a152a2b151ba)) = box12112_21_gram722_run32 := by decide +kernel

private theorem box12112_21_gram722_run : box12112_21_gram721_left.bind (run row12112Orientation.signs 41 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b36272857563b2637263b372b3627285a19476837563b2637263b372916265326132) = box12112_21_gram722_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b36272857563b2637263b372b3627285a19476837563b2637263b372916265326132 box12112_21_gram722_run0_eq (box12112_21_gram722_run32_eq)

def box12112_21_gram722 : Tree 12 := .close 41 0xb1a2a152a2b1a25151bab1a5a152a2b151bab1a5b563b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b36272857563b2637263b372b3627285a19476837563b2637263b372916265326132
private theorem box12112_21_gram722_checked : box12112_21_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram722_run (by decide +kernel)

private def box12112_21_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram721_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a152a2b8a8b572b3b873b563b263b372b3627285a1947563b2637263b362916265326132))).map Grid.toRows)
private def box12112_21_gram723_run0 : Option (Grid 12) := box12112_21_gram723_run0Rows.map Grid.ofRows
private theorem box12112_21_gram723_run0_eq : (box12112_21_gram721_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a152a2b8a8b572b3b873b563b263b372b3627285a1947563b2637263b362916265326132)) = box12112_21_gram723_run0 := by decide +kernel

private theorem box12112_21_gram723_run : box12112_21_gram721_right.bind (run row12112Orientation.signs 32 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a152a2b8a8b572b3b873b563b263b372b3627285a1947563b2637263b362916265326132) = box12112_21_gram723_run0 :=
  box12112_21_gram723_run0_eq

def box12112_21_gram723 : Tree 12 := .close 32 0xb1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a152a2b8a8b572b3b873b563b263b372b3627285a1947563b2637263b362916265326132
private theorem box12112_21_gram723_checked : box12112_21_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram723_run (by decide +kernel)

def box12112_21_gram721 : Tree 12 := .split 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130 3 6 (77331724767431) box12112_21_gram722 box12112_21_gram723
private theorem box12112_21_gram721_checked : box12112_21_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram720_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram721_run box12112_21_gram721_left_eq box12112_21_gram721_right_eq box12112_21_gram722_checked box12112_21_gram723_checked

private def box12112_21_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram720_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372728592717521b160728572837563b263b0634253513260322130))).map Grid.toRows)
private def box12112_21_gram724_run0 : Option (Grid 12) := box12112_21_gram724_run0Rows.map Grid.ofRows
private theorem box12112_21_gram724_run0_eq : (box12112_21_gram720_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372728592717521b160728572837563b263b0634253513260322130)) = box12112_21_gram724_run0 := by decide +kernel

private theorem box12112_21_gram724_run : box12112_21_gram720_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372728592717521b160728572837563b263b0634253513260322130) = box12112_21_gram724_run0 :=
  box12112_21_gram724_run0_eq

private def box12112_21_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram724_run0 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram724_left : Option (Grid 12) := box12112_21_gram724_leftRows.map Grid.ofRows
private theorem box12112_21_gram724_left_eq : splitChild? row12112Orientation.signs box12112_21_gram724_run0 0 0 3 6 (77331724767431) false = box12112_21_gram724_left := by decide +kernel

private def box12112_21_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram724_run0 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram724_right : Option (Grid 12) := box12112_21_gram724_rightRows.map Grid.ofRows
private theorem box12112_21_gram724_right_eq : splitChild? row12112Orientation.signs box12112_21_gram724_run0 0 0 3 6 (77331724767431) true = box12112_21_gram724_right := by decide +kernel

private def box12112_21_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram724_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37272857563b2637063b372a19476839162653261326032))).map Grid.toRows)
private def box12112_21_gram725_run0 : Option (Grid 12) := box12112_21_gram725_run0Rows.map Grid.ofRows
private theorem box12112_21_gram725_run0_eq : (box12112_21_gram724_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37272857563b2637063b372a19476839162653261326032)) = box12112_21_gram725_run0 := by decide +kernel

private theorem box12112_21_gram725_run : box12112_21_gram724_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b37272857563b2637063b372a19476839162653261326032) = box12112_21_gram725_run0 :=
  box12112_21_gram725_run0_eq

private def box12112_21_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram725_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram725_left : Option (Grid 12) := box12112_21_gram725_leftRows.map Grid.ofRows
private theorem box12112_21_gram725_left_eq : splitChild? row12112Orientation.signs box12112_21_gram725_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram725_left := by decide +kernel

private def box12112_21_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram725_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram725_right : Option (Grid 12) := box12112_21_gram725_rightRows.map Grid.ofRows
private theorem box12112_21_gram725_right_eq : splitChild? row12112Orientation.signs box12112_21_gram725_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram725_right := by decide +kernel

private def box12112_21_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram725_left.bind (run row12112Orientation.signs 32 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b1724391b263b372936292717285b263b3727521728572837183b263b372815281327280))).map Grid.toRows)
private def box12112_21_gram726_run0 : Option (Grid 12) := box12112_21_gram726_run0Rows.map Grid.ofRows
private theorem box12112_21_gram726_run0_eq : (box12112_21_gram725_left.bind (run row12112Orientation.signs 32 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b1724391b263b372936292717285b263b3727521728572837183b263b372815281327280)) = box12112_21_gram726_run0 := by decide +kernel

private def box12112_21_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram726_run0.bind (run row12112Orientation.signs 26 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432))).map Grid.toRows)
private def box12112_21_gram726_run32 : Option (Grid 12) := box12112_21_gram726_run32Rows.map Grid.ofRows
private theorem box12112_21_gram726_run32_eq : (box12112_21_gram726_run0.bind (run row12112Orientation.signs 26 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432)) = box12112_21_gram726_run32 := by decide +kernel

private theorem box12112_21_gram726_run : box12112_21_gram725_left.bind (run row12112Orientation.signs 58 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b1724391b263b372936292717285b263b3727521728572837183b263b372815281327280) = box12112_21_gram726_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b1724391b263b372936292717285b263b3727521728572837183b263b372815281327280 box12112_21_gram726_run0_eq (box12112_21_gram726_run32_eq)

def box12112_21_gram726 : Tree 12 := .close 58 0x54b1b521b42154ba51ba4296b1a4a152b432a2b16451425154ba51bab1a4b563b372a152b432a2b1b1a4b263b372b172a152b432a2b14210b1a5b563b263b372b172a152a2b14031b1a5b563b263b372b1724391b263b372936292717285b263b3727521728572837183b263b372815281327280
private theorem box12112_21_gram726_checked : box12112_21_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram725_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram726_run (by decide +kernel)

private def box12112_21_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram725_right.bind (run row12112Orientation.signs 3 0x403143919362))).map Grid.toRows)
private def box12112_21_gram727_run0 : Option (Grid 12) := box12112_21_gram727_run0Rows.map Grid.ofRows
private theorem box12112_21_gram727_run0_eq : (box12112_21_gram725_right.bind (run row12112Orientation.signs 3 0x403143919362)) = box12112_21_gram727_run0 := by decide +kernel

private theorem box12112_21_gram727_run : box12112_21_gram725_right.bind (run row12112Orientation.signs 3 0x403143919362) = box12112_21_gram727_run0 :=
  box12112_21_gram727_run0_eq

private def box12112_21_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram727_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram727_left : Option (Grid 12) := box12112_21_gram727_leftRows.map Grid.ofRows
private theorem box12112_21_gram727_left_eq : splitChild? row12112Orientation.signs box12112_21_gram727_run0 0 0 2 3 (71184355103728) false = box12112_21_gram727_left := by decide +kernel

private def box12112_21_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram727_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram727_right : Option (Grid 12) := box12112_21_gram727_rightRows.map Grid.ofRows
private theorem box12112_21_gram727_right_eq : splitChild? row12112Orientation.signs box12112_21_gram727_run0 0 0 2 3 (71184355103728) true = box12112_21_gram727_right := by decide +kernel

private def box12112_21_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram727_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132813251322130))).map Grid.toRows)
private def box12112_21_gram728_run0 : Option (Grid 12) := box12112_21_gram728_run0Rows.map Grid.ofRows
private theorem box12112_21_gram728_run0_eq : (box12112_21_gram727_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132813251322130)) = box12112_21_gram728_run0 := by decide +kernel

private theorem box12112_21_gram728_run : box12112_21_gram727_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132813251322130) = box12112_21_gram728_run0 :=
  box12112_21_gram728_run0_eq

def box12112_21_gram728 : Tree 12 := .close 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132813251322130
private theorem box12112_21_gram728_checked : box12112_21_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram727_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram728_run (by decide +kernel)

private def box12112_21_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram727_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a57285a19472837183b563b2634253b372916281526532b132813251322130))).map Grid.toRows)
private def box12112_21_gram729_run0 : Option (Grid 12) := box12112_21_gram729_run0Rows.map Grid.ofRows
private theorem box12112_21_gram729_run0_eq : (box12112_21_gram727_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a57285a19472837183b563b2634253b372916281526532b132813251322130)) = box12112_21_gram729_run0 := by decide +kernel

private theorem box12112_21_gram729_run : box12112_21_gram727_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a57285a19472837183b563b2634253b372916281526532b132813251322130) = box12112_21_gram729_run0 :=
  box12112_21_gram729_run0_eq

def box12112_21_gram729 : Tree 12 := .close 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a57285a19472837183b563b2634253b372916281526532b132813251322130
private theorem box12112_21_gram729_checked : box12112_21_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram729_run (by decide +kernel)

def box12112_21_gram727 : Tree 12 := .split 3 0x403143919362 2 3 (71184355103728) box12112_21_gram728 box12112_21_gram729
private theorem box12112_21_gram727_checked : box12112_21_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram725_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram727_run box12112_21_gram727_left_eq box12112_21_gram727_right_eq box12112_21_gram728_checked box12112_21_gram729_checked

def box12112_21_gram725 : Tree 12 := .split 17 0xb263b372b263b372b263b37272857563b2637063b372a19476839162653261326032 2 8 (-127832457398718) box12112_21_gram726 box12112_21_gram727
private theorem box12112_21_gram725_checked : box12112_21_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram724_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram725_run box12112_21_gram725_left_eq box12112_21_gram725_right_eq box12112_21_gram726_checked box12112_21_gram727_checked

private def box12112_21_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram724_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1645154bab1a5b563b263b372b362b432b13243914210b263b37293629271403172857563b2637263b372b3624391a1947683b263b372b3629362916265326132))).map Grid.toRows)
private def box12112_21_gram730_run0 : Option (Grid 12) := box12112_21_gram730_run0Rows.map Grid.ofRows
private theorem box12112_21_gram730_run0_eq : (box12112_21_gram724_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1645154bab1a5b563b263b372b362b432b13243914210b263b37293629271403172857563b2637263b372b3624391a1947683b263b372b3629362916265326132)) = box12112_21_gram730_run0 := by decide +kernel

private def box12112_21_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram730_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1))).map Grid.toRows)
private def box12112_21_gram730_run32 : Option (Grid 12) := box12112_21_gram730_run32Rows.map Grid.ofRows
private theorem box12112_21_gram730_run32_eq : (box12112_21_gram730_run0.bind (run row12112Orientation.signs 15 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1)) = box12112_21_gram730_run32 := by decide +kernel

private theorem box12112_21_gram730_run : box12112_21_gram724_right.bind (run row12112Orientation.signs 47 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1645154bab1a5b563b263b372b362b432b13243914210b263b37293629271403172857563b2637263b372b3624391a1947683b263b372b3629362916265326132) = box12112_21_gram730_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1645154bab1a5b563b263b372b362b432b13243914210b263b37293629271403172857563b2637263b372b3624391a1947683b263b372b3629362916265326132 box12112_21_gram730_run0_eq (box12112_21_gram730_run32_eq)

def box12112_21_gram730 : Tree 12 := .close 47 0xb1a4a152b432b132a2b143214296b1a4b263b372b362a152b432b132a2b1645154bab1a5b563b263b372b362b432b13243914210b263b37293629271403172857563b2637263b372b3624391a1947683b263b372b3629362916265326132
private theorem box12112_21_gram730_checked : box12112_21_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram724_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram730_run (by decide +kernel)

def box12112_21_gram724 : Tree 12 := .split 19 0xb263b372b263b372b263b372728592717521b160728572837563b263b0634253513260322130 3 6 (77331724767431) box12112_21_gram725 box12112_21_gram730
private theorem box12112_21_gram724_checked : box12112_21_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram720_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram724_run box12112_21_gram724_left_eq box12112_21_gram724_right_eq box12112_21_gram725_checked box12112_21_gram730_checked

def box12112_21_gram720 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram721 box12112_21_gram724
private theorem box12112_21_gram720_checked : box12112_21_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram720_run box12112_21_gram720_left_eq box12112_21_gram720_right_eq box12112_21_gram721_checked box12112_21_gram724_checked

def box12112_21_gram714 : Tree 12 := .split 4 0x7683516265326132 2 8 (-139263774643869) box12112_21_gram715 box12112_21_gram720
private theorem box12112_21_gram714_checked : box12112_21_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram714_run box12112_21_gram714_left_eq box12112_21_gram714_right_eq box12112_21_gram715_checked box12112_21_gram720_checked

private def box12112_21_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram713_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032))).map Grid.toRows)
private def box12112_21_gram731_run0 : Option (Grid 12) := box12112_21_gram731_run0Rows.map Grid.ofRows
private theorem box12112_21_gram731_run0_eq : (box12112_21_gram713_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032)) = box12112_21_gram731_run0 := by decide +kernel

private theorem box12112_21_gram731_run : box12112_21_gram713_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032) = box12112_21_gram731_run0 :=
  box12112_21_gram731_run0_eq

private def box12112_21_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram731_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram731_left : Option (Grid 12) := box12112_21_gram731_leftRows.map Grid.ofRows
private theorem box12112_21_gram731_left_eq : splitChild? row12112Orientation.signs box12112_21_gram731_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram731_left := by decide +kernel

private def box12112_21_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram731_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram731_right : Option (Grid 12) := box12112_21_gram731_rightRows.map Grid.ofRows
private theorem box12112_21_gram731_right_eq : splitChild? row12112Orientation.signs box12112_21_gram731_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram731_right := by decide +kernel

private def box12112_21_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram731_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263b372752172857283b263))).map Grid.toRows)
private def box12112_21_gram732_run0 : Option (Grid 12) := box12112_21_gram732_run0Rows.map Grid.ofRows
private theorem box12112_21_gram732_run0_eq : (box12112_21_gram731_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263b372752172857283b263)) = box12112_21_gram732_run0 := by decide +kernel

private theorem box12112_21_gram732_run : box12112_21_gram731_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263b372752172857283b263) = box12112_21_gram732_run0 :=
  box12112_21_gram732_run0_eq

private def box12112_21_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram732_run0 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram732_left : Option (Grid 12) := box12112_21_gram732_leftRows.map Grid.ofRows
private theorem box12112_21_gram732_left_eq : splitChild? row12112Orientation.signs box12112_21_gram732_run0 0 0 2 3 (64579533259247) false = box12112_21_gram732_left := by decide +kernel

private def box12112_21_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram732_run0 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram732_right : Option (Grid 12) := box12112_21_gram732_rightRows.map Grid.ofRows
private theorem box12112_21_gram732_right_eq : splitChild? row12112Orientation.signs box12112_21_gram732_run0 0 0 2 3 (64579533259247) true = box12112_21_gram732_right := by decide +kernel

private def box12112_21_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram732_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130))).map Grid.toRows)
private def box12112_21_gram733_run0 : Option (Grid 12) := box12112_21_gram733_run0Rows.map Grid.ofRows
private theorem box12112_21_gram733_run0_eq : (box12112_21_gram732_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130)) = box12112_21_gram733_run0 := by decide +kernel

private def box12112_21_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram733_run0.bind (run row12112Orientation.signs 12 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873))).map Grid.toRows)
private def box12112_21_gram733_run32 : Option (Grid 12) := box12112_21_gram733_run32Rows.map Grid.ofRows
private theorem box12112_21_gram733_run32_eq : (box12112_21_gram733_run0.bind (run row12112Orientation.signs 12 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873)) = box12112_21_gram733_run32 := by decide +kernel

private theorem box12112_21_gram733_run : box12112_21_gram732_left.bind (run row12112Orientation.signs 44 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130) = box12112_21_gram733_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130 box12112_21_gram733_run0_eq (box12112_21_gram733_run32_eq)

def box12112_21_gram733 : Tree 12 := .close 44 0xa1b2b1a2a152b132a25151baa2b8a8b5a194b583b183b873b263b372b1729172b362a152b5327132513253b8a2b8a8b5728572b3b873b563b263b372b3627521728572837183b263b372b362815275326532813251322130
private theorem box12112_21_gram733_checked : box12112_21_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram733_run (by decide +kernel)

private def box12112_21_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram732_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram734_run0 : Option (Grid 12) := box12112_21_gram734_run0Rows.map Grid.ofRows
private theorem box12112_21_gram734_run0_eq : (box12112_21_gram732_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram734_run0 := by decide +kernel

private theorem box12112_21_gram734_run : box12112_21_gram732_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram734_run0 :=
  box12112_21_gram734_run0_eq

def box12112_21_gram734 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram734_checked : box12112_21_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram734_run (by decide +kernel)

def box12112_21_gram732 : Tree 12 := .split 19 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263b372752172857283b263 2 3 (64579533259247) box12112_21_gram733 box12112_21_gram734
private theorem box12112_21_gram732_checked : box12112_21_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram732_run box12112_21_gram732_left_eq box12112_21_gram732_right_eq box12112_21_gram733_checked box12112_21_gram734_checked

private def box12112_21_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram731_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_21_gram735_run0 : Option (Grid 12) := box12112_21_gram735_run0Rows.map Grid.ofRows
private theorem box12112_21_gram735_run0_eq : (box12112_21_gram731_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263)) = box12112_21_gram735_run0 := by decide +kernel

private theorem box12112_21_gram735_run : box12112_21_gram731_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263) = box12112_21_gram735_run0 :=
  box12112_21_gram735_run0_eq

private def box12112_21_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram735_run0 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram735_left : Option (Grid 12) := box12112_21_gram735_leftRows.map Grid.ofRows
private theorem box12112_21_gram735_left_eq : splitChild? row12112Orientation.signs box12112_21_gram735_run0 0 0 2 3 (64579533259247) false = box12112_21_gram735_left := by decide +kernel

private def box12112_21_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram735_run0 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram735_right : Option (Grid 12) := box12112_21_gram735_rightRows.map Grid.ofRows
private theorem box12112_21_gram735_right_eq : splitChild? row12112Orientation.signs box12112_21_gram735_run0 0 0 2 3 (64579533259247) true = box12112_21_gram735_right := by decide +kernel

private def box12112_21_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram735_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3628152653251322130))).map Grid.toRows)
private def box12112_21_gram736_run0 : Option (Grid 12) := box12112_21_gram736_run0Rows.map Grid.ofRows
private theorem box12112_21_gram736_run0_eq : (box12112_21_gram735_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3628152653251322130)) = box12112_21_gram736_run0 := by decide +kernel

private theorem box12112_21_gram736_run : box12112_21_gram735_left.bind (run row12112Orientation.signs 32 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3628152653251322130) = box12112_21_gram736_run0 :=
  box12112_21_gram736_run0_eq

def box12112_21_gram736 : Tree 12 := .close 32 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b372b1729172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3628152653251322130
private theorem box12112_21_gram736_checked : box12112_21_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram735_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram736_run (by decide +kernel)

private def box12112_21_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram735_right.bind (run row12112Orientation.signs 32 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3b263b372b3629362b132a721752172b3b263b372b3627285b263b372a25175217285a19471837563b2637263b372b36291628152653281326132513292712130))).map Grid.toRows)
private def box12112_21_gram737_run0 : Option (Grid 12) := box12112_21_gram737_run0Rows.map Grid.ofRows
private theorem box12112_21_gram737_run0_eq : (box12112_21_gram735_right.bind (run row12112Orientation.signs 32 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3b263b372b3629362b132a721752172b3b263b372b3627285b263b372a25175217285a19471837563b2637263b372b36291628152653281326132513292712130)) = box12112_21_gram737_run0 := by decide +kernel

private def box12112_21_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3))).map Grid.toRows)
private def box12112_21_gram737_run32 : Option (Grid 12) := box12112_21_gram737_run32Rows.map Grid.ofRows
private theorem box12112_21_gram737_run32_eq : (box12112_21_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3)) = box12112_21_gram737_run32 := by decide +kernel

private def box12112_21_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram737_run32.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_21_gram737_run64 : Option (Grid 12) := box12112_21_gram737_run64Rows.map Grid.ofRows
private theorem box12112_21_gram737_run64_eq : (box12112_21_gram737_run32.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_21_gram737_run64 := by decide +kernel

private theorem box12112_21_gram737_run : box12112_21_gram735_right.bind (run row12112Orientation.signs 65 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3b263b372b3629362b132a721752172b3b263b372b3627285b263b372a25175217285a19471837563b2637263b372b36291628152653281326132513292712130) = box12112_21_gram737_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3b263b372b3629362b132a721752172b3b263b372b3627285b263b372a25175217285a19471837563b2637263b372b36291628152653281326132513292712130 box12112_21_gram737_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3 box12112_21_gram737_run32_eq (box12112_21_gram737_run64_eq))

def box12112_21_gram737 : Tree 12 := .close 65 0xb1a4a152b4324321421042a5a2b3a321a3b8b873b372b362a152a2b14391a25172b3b263b372b362b132a132a2b1a3b8a3b772b3b873b263b372b172b362728572b3b263b372b3629362b132a721752172b3b263b372b3627285b263b372a25175217285a19471837563b2637263b372b36291628152653281326132513292712130
private theorem box12112_21_gram737_checked : box12112_21_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram735_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram737_run (by decide +kernel)

def box12112_21_gram735 : Tree 12 := .split 14 0xb263b372b263b372b362b263b372b263b372b362b263b3727285b263 2 3 (64579533259247) box12112_21_gram736 box12112_21_gram737
private theorem box12112_21_gram735_checked : box12112_21_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram731_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram735_run box12112_21_gram735_left_eq box12112_21_gram735_right_eq box12112_21_gram736_checked box12112_21_gram737_checked

def box12112_21_gram731 : Tree 12 := .split 10 0x756372635132b12051207683b063506365326032 2 8 (-139263774643869) box12112_21_gram732 box12112_21_gram735
private theorem box12112_21_gram731_checked : box12112_21_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram713_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram731_run box12112_21_gram731_left_eq box12112_21_gram731_right_eq box12112_21_gram732_checked box12112_21_gram735_checked

def box12112_21_gram713 : Tree 12 := .split 1 0x2130 3 6 (89197175071735) box12112_21_gram714 box12112_21_gram731
theorem box12112_21_gram713_checked : box12112_21_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram705_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram713_run box12112_21_gram713_left_eq box12112_21_gram713_right_eq box12112_21_gram714_checked box12112_21_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private def box12112_21_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram628_right.bind (run row12112Orientation.signs 4 0x7563768351626132))).map Grid.toRows)
private def box12112_21_gram654_run0 : Option (Grid 12) := box12112_21_gram654_run0Rows.map Grid.ofRows
private theorem box12112_21_gram654_run0_eq : (box12112_21_gram628_right.bind (run row12112Orientation.signs 4 0x7563768351626132)) = box12112_21_gram654_run0 := by decide +kernel

private theorem box12112_21_gram654_run : box12112_21_gram628_right.bind (run row12112Orientation.signs 4 0x7563768351626132) = box12112_21_gram654_run0 :=
  box12112_21_gram654_run0_eq

private def box12112_21_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram654_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram654_left : Option (Grid 12) := box12112_21_gram654_leftRows.map Grid.ofRows
private theorem box12112_21_gram654_left_eq : splitChild? row12112Orientation.signs box12112_21_gram654_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram654_left := by decide +kernel

private def box12112_21_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram654_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram654_right : Option (Grid 12) := box12112_21_gram654_rightRows.map Grid.ofRows
private theorem box12112_21_gram654_right_eq : splitChild? row12112Orientation.signs box12112_21_gram654_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram654_right := by decide +kernel

private theorem box12112_21_gram655_run : box12112_21_gram654_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram654_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram654_left

private def box12112_21_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram654_left 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram655_left : Option (Grid 12) := box12112_21_gram655_leftRows.map Grid.ofRows
private theorem box12112_21_gram655_left_eq : splitChild? row12112Orientation.signs box12112_21_gram654_left 0 0 2 3 (64579533259247) false = box12112_21_gram655_left := by decide +kernel

private def box12112_21_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram654_left 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram655_right : Option (Grid 12) := box12112_21_gram655_rightRows.map Grid.ofRows
private theorem box12112_21_gram655_right_eq : splitChild? row12112Orientation.signs box12112_21_gram654_left 0 0 2 3 (64579533259247) true = box12112_21_gram655_right := by decide +kernel

private def box12112_21_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram655_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b37292717285b263752172837183b1628152813251322130))).map Grid.toRows)
private def box12112_21_gram656_run0 : Option (Grid 12) := box12112_21_gram656_run0Rows.map Grid.ofRows
private theorem box12112_21_gram656_run0_eq : (box12112_21_gram655_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b37292717285b263752172837183b1628152813251322130)) = box12112_21_gram656_run0 := by decide +kernel

private theorem box12112_21_gram656_run : box12112_21_gram655_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b37292717285b263752172837183b1628152813251322130) = box12112_21_gram656_run0 :=
  box12112_21_gram656_run0_eq

private def box12112_21_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram656_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram656_left : Option (Grid 12) := box12112_21_gram656_leftRows.map Grid.ofRows
private theorem box12112_21_gram656_left_eq : splitChild? row12112Orientation.signs box12112_21_gram656_run0 0 0 3 6 (53600824158824) false = box12112_21_gram656_left := by decide +kernel

private def box12112_21_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram656_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram656_right : Option (Grid 12) := box12112_21_gram656_rightRows.map Grid.ofRows
private theorem box12112_21_gram656_right_eq : splitChild? row12112Orientation.signs box12112_21_gram656_run0 0 0 3 6 (53600824158824) true = box12112_21_gram656_right := by decide +kernel

private def box12112_21_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram656_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152a2b1b321b1a5a1949183b563b26393626532b132))).map Grid.toRows)
private def box12112_21_gram657_run0 : Option (Grid 12) := box12112_21_gram657_run0Rows.map Grid.ofRows
private theorem box12112_21_gram657_run0_eq : (box12112_21_gram656_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152a2b1b321b1a5a1949183b563b26393626532b132)) = box12112_21_gram657_run0 := by decide +kernel

private theorem box12112_21_gram657_run : box12112_21_gram656_left.bind (run row12112Orientation.signs 15 0x51bab1a5b563b372a152a2b1b321b1a5a1949183b563b26393626532b132) = box12112_21_gram657_run0 :=
  box12112_21_gram657_run0_eq

def box12112_21_gram657 : Tree 12 := .close 15 0x51bab1a5b563b372a152a2b1b321b1a5a1949183b563b26393626532b132
private theorem box12112_21_gram657_checked : box12112_21_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram656_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram657_run (by decide +kernel)

private def box12112_21_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram656_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_21_gram658_run0 : Option (Grid 12) := box12112_21_gram658_run0Rows.map Grid.ofRows
private theorem box12112_21_gram658_run0_eq : (box12112_21_gram656_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_21_gram658_run0 := by decide +kernel

private theorem box12112_21_gram658_run : box12112_21_gram656_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_21_gram658_run0 :=
  box12112_21_gram658_run0_eq

private def box12112_21_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram658_run0 0 0 2 8 (-150695091889020) false).map Grid.toRows)
private def box12112_21_gram658_left : Option (Grid 12) := box12112_21_gram658_leftRows.map Grid.ofRows
private theorem box12112_21_gram658_left_eq : splitChild? row12112Orientation.signs box12112_21_gram658_run0 0 0 2 8 (-150695091889020) false = box12112_21_gram658_left := by decide +kernel

private def box12112_21_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram658_run0 0 0 2 8 (-150695091889020) true).map Grid.toRows)
private def box12112_21_gram658_right : Option (Grid 12) := box12112_21_gram658_rightRows.map Grid.ofRows
private theorem box12112_21_gram658_right_eq : splitChild? row12112Orientation.signs box12112_21_gram658_run0 0 0 2 8 (-150695091889020) true = box12112_21_gram658_right := by decide +kernel

private def box12112_21_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram658_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram659_run0 : Option (Grid 12) := box12112_21_gram659_run0Rows.map Grid.ofRows
private theorem box12112_21_gram659_run0_eq : (box12112_21_gram658_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram659_run0 := by decide +kernel

private theorem box12112_21_gram659_run : box12112_21_gram658_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram659_run0 :=
  box12112_21_gram659_run0_eq

def box12112_21_gram659 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram659_checked : box12112_21_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram658_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram659_run (by decide +kernel)

private def box12112_21_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram658_right.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285))).map Grid.toRows)
private def box12112_21_gram660_run0 : Option (Grid 12) := box12112_21_gram660_run0Rows.map Grid.ofRows
private theorem box12112_21_gram660_run0_eq : (box12112_21_gram658_right.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285)) = box12112_21_gram660_run0 := by decide +kernel

private theorem box12112_21_gram660_run : box12112_21_gram658_right.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285) = box12112_21_gram660_run0 :=
  box12112_21_gram660_run0_eq

def box12112_21_gram660 : Tree 12 := .close 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a194b563b263b372b172917271327285
private theorem box12112_21_gram660_checked : box12112_21_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram658_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram660_run (by decide +kernel)

def box12112_21_gram658 : Tree 12 := .split 1 0x6532 2 8 (-150695091889020) box12112_21_gram659 box12112_21_gram660
private theorem box12112_21_gram658_checked : box12112_21_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram656_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram658_run box12112_21_gram658_left_eq box12112_21_gram658_right_eq box12112_21_gram659_checked box12112_21_gram660_checked

def box12112_21_gram656 : Tree 12 := .split 18 0xb372b263b372b263b372b263b37292717285b263752172837183b1628152813251322130 3 6 (53600824158824) box12112_21_gram657 box12112_21_gram658
private theorem box12112_21_gram656_checked : box12112_21_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram655_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram656_run box12112_21_gram656_left_eq box12112_21_gram656_right_eq box12112_21_gram657_checked box12112_21_gram658_checked

private def box12112_21_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram655_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram661_run0 : Option (Grid 12) := box12112_21_gram661_run0Rows.map Grid.ofRows
private theorem box12112_21_gram661_run0_eq : (box12112_21_gram655_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram661_run0 := by decide +kernel

private theorem box12112_21_gram661_run : box12112_21_gram655_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram661_run0 :=
  box12112_21_gram661_run0_eq

def box12112_21_gram661 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram661_checked : box12112_21_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram655_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram661_run (by decide +kernel)

def box12112_21_gram655 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram656 box12112_21_gram661
private theorem box12112_21_gram655_checked : box12112_21_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram655_run box12112_21_gram655_left_eq box12112_21_gram655_right_eq box12112_21_gram656_checked box12112_21_gram661_checked

private def box12112_21_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram654_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_21_gram662_run0 : Option (Grid 12) := box12112_21_gram662_run0Rows.map Grid.ofRows
private theorem box12112_21_gram662_run0_eq : (box12112_21_gram654_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_21_gram662_run0 := by decide +kernel

private theorem box12112_21_gram662_run : box12112_21_gram654_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_21_gram662_run0 :=
  box12112_21_gram662_run0_eq

private def box12112_21_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram662_run0 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram662_left : Option (Grid 12) := box12112_21_gram662_leftRows.map Grid.ofRows
private theorem box12112_21_gram662_left_eq : splitChild? row12112Orientation.signs box12112_21_gram662_run0 0 0 2 3 (64579533259247) false = box12112_21_gram662_left := by decide +kernel

private def box12112_21_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram662_run0 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram662_right : Option (Grid 12) := box12112_21_gram662_rightRows.map Grid.ofRows
private theorem box12112_21_gram662_right_eq : splitChild? row12112Orientation.signs box12112_21_gram662_run0 0 0 2 3 (64579533259247) true = box12112_21_gram662_right := by decide +kernel

private def box12112_21_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram662_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130))).map Grid.toRows)
private def box12112_21_gram663_run0 : Option (Grid 12) := box12112_21_gram663_run0Rows.map Grid.ofRows
private theorem box12112_21_gram663_run0_eq : (box12112_21_gram662_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130)) = box12112_21_gram663_run0 := by decide +kernel

private theorem box12112_21_gram663_run : box12112_21_gram662_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130) = box12112_21_gram663_run0 :=
  box12112_21_gram663_run0_eq

private def box12112_21_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram663_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram663_left : Option (Grid 12) := box12112_21_gram663_leftRows.map Grid.ofRows
private theorem box12112_21_gram663_left_eq : splitChild? row12112Orientation.signs box12112_21_gram663_run0 0 0 3 6 (53600824158824) false = box12112_21_gram663_left := by decide +kernel

private def box12112_21_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram663_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram663_right : Option (Grid 12) := box12112_21_gram663_rightRows.map Grid.ofRows
private theorem box12112_21_gram663_right_eq : splitChild? row12112Orientation.signs box12112_21_gram663_run0 0 0 3 6 (53600824158824) true = box12112_21_gram663_right := by decide +kernel

private def box12112_21_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram663_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b263b3727285a19476837563b2639162653261326032))).map Grid.toRows)
private def box12112_21_gram664_run0 : Option (Grid 12) := box12112_21_gram664_run0Rows.map Grid.ofRows
private theorem box12112_21_gram664_run0_eq : (box12112_21_gram663_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b263b3727285a19476837563b2639162653261326032)) = box12112_21_gram664_run0 := by decide +kernel

private theorem box12112_21_gram664_run : box12112_21_gram663_left.bind (run row12112Orientation.signs 17 0xb263b372b263b37272857563b263b3727285a19476837563b2639162653261326032) = box12112_21_gram664_run0 :=
  box12112_21_gram664_run0_eq

private def box12112_21_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram664_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram664_left : Option (Grid 12) := box12112_21_gram664_leftRows.map Grid.ofRows
private theorem box12112_21_gram664_left_eq : splitChild? row12112Orientation.signs box12112_21_gram664_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram664_left := by decide +kernel

private def box12112_21_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram664_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram664_right : Option (Grid 12) := box12112_21_gram664_rightRows.map Grid.ofRows
private theorem box12112_21_gram664_right_eq : splitChild? row12112Orientation.signs box12112_21_gram664_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram664_right := by decide +kernel

private def box12112_21_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram664_left.bind (run row12112Orientation.signs 12 0xb263b3727285b263b3727521b263b3727132728575327283))).map Grid.toRows)
private def box12112_21_gram665_run0 : Option (Grid 12) := box12112_21_gram665_run0Rows.map Grid.ofRows
private theorem box12112_21_gram665_run0_eq : (box12112_21_gram664_left.bind (run row12112Orientation.signs 12 0xb263b3727285b263b3727521b263b3727132728575327283)) = box12112_21_gram665_run0 := by decide +kernel

private theorem box12112_21_gram665_run : box12112_21_gram664_left.bind (run row12112Orientation.signs 12 0xb263b3727285b263b3727521b263b3727132728575327283) = box12112_21_gram665_run0 :=
  box12112_21_gram665_run0_eq

private def box12112_21_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram665_run0 0 0 2 3 (57974711414766) false).map Grid.toRows)
private def box12112_21_gram665_left : Option (Grid 12) := box12112_21_gram665_leftRows.map Grid.ofRows
private theorem box12112_21_gram665_left_eq : splitChild? row12112Orientation.signs box12112_21_gram665_run0 0 0 2 3 (57974711414766) false = box12112_21_gram665_left := by decide +kernel

private def box12112_21_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram665_run0 0 0 2 3 (57974711414766) true).map Grid.toRows)
private def box12112_21_gram665_right : Option (Grid 12) := box12112_21_gram665_rightRows.map Grid.ofRows
private theorem box12112_21_gram665_right_eq : splitChild? row12112Orientation.signs box12112_21_gram665_run0 0 0 2 3 (57974711414766) true = box12112_21_gram665_right := by decide +kernel

private def box12112_21_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram665_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b37291626532b132613251322130))).map Grid.toRows)
private def box12112_21_gram666_run0 : Option (Grid 12) := box12112_21_gram666_run0Rows.map Grid.ofRows
private theorem box12112_21_gram666_run0_eq : (box12112_21_gram665_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b37291626532b132613251322130)) = box12112_21_gram666_run0 := by decide +kernel

private theorem box12112_21_gram666_run : box12112_21_gram665_left.bind (run row12112Orientation.signs 11 0xb1a5a194b5635382b37291626532b132613251322130) = box12112_21_gram666_run0 :=
  box12112_21_gram666_run0_eq

def box12112_21_gram666 : Tree 12 := .close 11 0xb1a5a194b5635382b37291626532b132613251322130
private theorem box12112_21_gram666_checked : box12112_21_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram666_run (by decide +kernel)

private def box12112_21_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram665_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5639362b132813251322130))).map Grid.toRows)
private def box12112_21_gram667_run0 : Option (Grid 12) := box12112_21_gram667_run0Rows.map Grid.ofRows
private theorem box12112_21_gram667_run0_eq : (box12112_21_gram665_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5639362b132813251322130)) = box12112_21_gram667_run0 := by decide +kernel

private theorem box12112_21_gram667_run : box12112_21_gram665_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5639362b132813251322130) = box12112_21_gram667_run0 :=
  box12112_21_gram667_run0_eq

def box12112_21_gram667 : Tree 12 := .close 10 0x51bab1a5a1949183b5639362b132813251322130
private theorem box12112_21_gram667_checked : box12112_21_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram665_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram667_run (by decide +kernel)

def box12112_21_gram665 : Tree 12 := .split 12 0xb263b3727285b263b3727521b263b3727132728575327283 2 3 (57974711414766) box12112_21_gram666 box12112_21_gram667
private theorem box12112_21_gram665_checked : box12112_21_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram665_run box12112_21_gram665_left_eq box12112_21_gram665_right_eq box12112_21_gram666_checked box12112_21_gram667_checked

private def box12112_21_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram664_right.bind (run row12112Orientation.signs 32 0xb194b983b873b4a2b3729362b832b132a2b142b14251b321a150a0b8549695869286a8b5b1a5b863b563b263b0638063b372b172a052863265327132513250327283b263506353825082b3728652))).map Grid.toRows)
private def box12112_21_gram668_run0 : Option (Grid 12) := box12112_21_gram668_run0Rows.map Grid.ofRows
private theorem box12112_21_gram668_run0_eq : (box12112_21_gram664_right.bind (run row12112Orientation.signs 32 0xb194b983b873b4a2b3729362b832b132a2b142b14251b321a150a0b8549695869286a8b5b1a5b863b563b263b0638063b372b172a052863265327132513250327283b263506353825082b3728652)) = box12112_21_gram668_run0 := by decide +kernel

private def box12112_21_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram668_run0.bind (run row12112Orientation.signs 7 0xb194b983b873b4a2b3729362b832))).map Grid.toRows)
private def box12112_21_gram668_run32 : Option (Grid 12) := box12112_21_gram668_run32Rows.map Grid.ofRows
private theorem box12112_21_gram668_run32_eq : (box12112_21_gram668_run0.bind (run row12112Orientation.signs 7 0xb194b983b873b4a2b3729362b832)) = box12112_21_gram668_run32 := by decide +kernel

private theorem box12112_21_gram668_run : box12112_21_gram664_right.bind (run row12112Orientation.signs 39 0xb194b983b873b4a2b3729362b832b132a2b142b14251b321a150a0b8549695869286a8b5b1a5b863b563b263b0638063b372b172a052863265327132513250327283b263506353825082b3728652) = box12112_21_gram668_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb194b983b873b4a2b3729362b832b132a2b142b14251b321a150a0b8549695869286a8b5b1a5b863b563b263b0638063b372b172a052863265327132513250327283b263506353825082b3728652 box12112_21_gram668_run0_eq (box12112_21_gram668_run32_eq)

def box12112_21_gram668 : Tree 12 := .close 39 0xb194b983b873b4a2b3729362b832b132a2b142b14251b321a150a0b8549695869286a8b5b1a5b863b563b263b0638063b372b172a052863265327132513250327283b263506353825082b3728652
private theorem box12112_21_gram668_checked : box12112_21_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram664_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram668_run (by decide +kernel)

def box12112_21_gram664 : Tree 12 := .split 17 0xb263b372b263b37272857563b263b3727285a19476837563b2639162653261326032 2 8 (-127832457398718) box12112_21_gram665 box12112_21_gram668
private theorem box12112_21_gram664_checked : box12112_21_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram663_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram664_run box12112_21_gram664_left_eq box12112_21_gram664_right_eq box12112_21_gram665_checked box12112_21_gram668_checked

private def box12112_21_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram663_right.bind (run row12112Orientation.signs 7 0x7285a1947563b263916265326132))).map Grid.toRows)
private def box12112_21_gram669_run0 : Option (Grid 12) := box12112_21_gram669_run0Rows.map Grid.ofRows
private theorem box12112_21_gram669_run0_eq : (box12112_21_gram663_right.bind (run row12112Orientation.signs 7 0x7285a1947563b263916265326132)) = box12112_21_gram669_run0 := by decide +kernel

private theorem box12112_21_gram669_run : box12112_21_gram663_right.bind (run row12112Orientation.signs 7 0x7285a1947563b263916265326132) = box12112_21_gram669_run0 :=
  box12112_21_gram669_run0_eq

private def box12112_21_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram669_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram669_left : Option (Grid 12) := box12112_21_gram669_leftRows.map Grid.ofRows
private theorem box12112_21_gram669_left_eq : splitChild? row12112Orientation.signs box12112_21_gram669_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram669_left := by decide +kernel

private def box12112_21_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram669_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram669_right : Option (Grid 12) := box12112_21_gram669_rightRows.map Grid.ofRows
private theorem box12112_21_gram669_right_eq : splitChild? row12112Orientation.signs box12112_21_gram669_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram669_right := by decide +kernel

private def box12112_21_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram669_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37272857283b263b372))).map Grid.toRows)
private def box12112_21_gram670_run0 : Option (Grid 12) := box12112_21_gram670_run0Rows.map Grid.ofRows
private theorem box12112_21_gram670_run0_eq : (box12112_21_gram669_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37272857283b263b372)) = box12112_21_gram670_run0 := by decide +kernel

private theorem box12112_21_gram670_run : box12112_21_gram669_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37272857283b263b372) = box12112_21_gram670_run0 :=
  box12112_21_gram670_run0_eq

private def box12112_21_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram670_run0 0 0 2 3 (57974711414766) false).map Grid.toRows)
private def box12112_21_gram670_left : Option (Grid 12) := box12112_21_gram670_leftRows.map Grid.ofRows
private theorem box12112_21_gram670_left_eq : splitChild? row12112Orientation.signs box12112_21_gram670_run0 0 0 2 3 (57974711414766) false = box12112_21_gram670_left := by decide +kernel

private def box12112_21_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram670_run0 0 0 2 3 (57974711414766) true).map Grid.toRows)
private def box12112_21_gram670_right : Option (Grid 12) := box12112_21_gram670_rightRows.map Grid.ofRows
private theorem box12112_21_gram670_right_eq : splitChild? row12112Orientation.signs box12112_21_gram670_run0 0 0 2 3 (57974711414766) true = box12112_21_gram670_right := by decide +kernel

private def box12112_21_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram670_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130))).map Grid.toRows)
private def box12112_21_gram671_run0 : Option (Grid 12) := box12112_21_gram671_run0Rows.map Grid.ofRows
private theorem box12112_21_gram671_run0_eq : (box12112_21_gram670_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130)) = box12112_21_gram671_run0 := by decide +kernel

private theorem box12112_21_gram671_run : box12112_21_gram670_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382b3729162b132613251322130) = box12112_21_gram671_run0 :=
  box12112_21_gram671_run0_eq

def box12112_21_gram671 : Tree 12 := .close 10 0xb1a5a194b5635382b3729162b132613251322130
private theorem box12112_21_gram671_checked : box12112_21_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram670_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram671_run (by decide +kernel)

private def box12112_21_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram670_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_21_gram672_run0 : Option (Grid 12) := box12112_21_gram672_run0Rows.map Grid.ofRows
private theorem box12112_21_gram672_run0_eq : (box12112_21_gram670_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130)) = box12112_21_gram672_run0 := by decide +kernel

private theorem box12112_21_gram672_run : box12112_21_gram670_right.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130) = box12112_21_gram672_run0 :=
  box12112_21_gram672_run0_eq

def box12112_21_gram672 : Tree 12 := .close 10 0x51bab1a5a194b56391626532b132613251322130
private theorem box12112_21_gram672_checked : box12112_21_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram672_run (by decide +kernel)

def box12112_21_gram670 : Tree 12 := .split 11 0xb372b263b372b263b372b263b37272857283b263b372 2 3 (57974711414766) box12112_21_gram671 box12112_21_gram672
private theorem box12112_21_gram670_checked : box12112_21_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram669_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram670_run box12112_21_gram670_left_eq box12112_21_gram670_right_eq box12112_21_gram671_checked box12112_21_gram672_checked

private def box12112_21_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram669_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372713251327283b2635382b372))).map Grid.toRows)
private def box12112_21_gram673_run0 : Option (Grid 12) := box12112_21_gram673_run0Rows.map Grid.ofRows
private theorem box12112_21_gram673_run0_eq : (box12112_21_gram669_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372713251327283b2635382b372)) = box12112_21_gram673_run0 := by decide +kernel

private theorem box12112_21_gram673_run : box12112_21_gram669_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372713251327283b2635382b372) = box12112_21_gram673_run0 :=
  box12112_21_gram673_run0_eq

def box12112_21_gram673 : Tree 12 := .close 11 0x21b7b1a5b563b263b372713251327283b2635382b372
private theorem box12112_21_gram673_checked : box12112_21_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram673_run (by decide +kernel)

def box12112_21_gram669 : Tree 12 := .split 7 0x7285a1947563b263916265326132 2 8 (-127832457398718) box12112_21_gram670 box12112_21_gram673
private theorem box12112_21_gram669_checked : box12112_21_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram663_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram669_run box12112_21_gram669_left_eq box12112_21_gram669_right_eq box12112_21_gram670_checked box12112_21_gram673_checked

def box12112_21_gram663 : Tree 12 := .split 5 0x7283b162513292712130 3 6 (53600824158824) box12112_21_gram664 box12112_21_gram669
private theorem box12112_21_gram663_checked : box12112_21_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram663_run box12112_21_gram663_left_eq box12112_21_gram663_right_eq box12112_21_gram664_checked box12112_21_gram669_checked

private def box12112_21_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram662_right.bind (run row12112Orientation.signs 13 0x72859271752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_21_gram674_run0 : Option (Grid 12) := box12112_21_gram674_run0Rows.map Grid.ofRows
private theorem box12112_21_gram674_run0_eq : (box12112_21_gram662_right.bind (run row12112Orientation.signs 13 0x72859271752172857521728371834253b1628152813251322130)) = box12112_21_gram674_run0 := by decide +kernel

private theorem box12112_21_gram674_run : box12112_21_gram662_right.bind (run row12112Orientation.signs 13 0x72859271752172857521728371834253b1628152813251322130) = box12112_21_gram674_run0 :=
  box12112_21_gram674_run0_eq

private def box12112_21_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram674_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram674_left : Option (Grid 12) := box12112_21_gram674_leftRows.map Grid.ofRows
private theorem box12112_21_gram674_left_eq : splitChild? row12112Orientation.signs box12112_21_gram674_run0 0 0 3 6 (53600824158824) false = box12112_21_gram674_left := by decide +kernel

private def box12112_21_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram674_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram674_right : Option (Grid 12) := box12112_21_gram674_rightRows.map Grid.ofRows
private theorem box12112_21_gram674_right_eq : splitChild? row12112Orientation.signs box12112_21_gram674_run0 0 0 3 6 (53600824158824) true = box12112_21_gram674_right := by decide +kernel

private def box12112_21_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram674_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362653261326032))).map Grid.toRows)
private def box12112_21_gram675_run0 : Option (Grid 12) := box12112_21_gram675_run0Rows.map Grid.ofRows
private theorem box12112_21_gram675_run0_eq : (box12112_21_gram674_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362653261326032)) = box12112_21_gram675_run0 := by decide +kernel

private theorem box12112_21_gram675_run : box12112_21_gram674_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362653261326032) = box12112_21_gram675_run0 :=
  box12112_21_gram675_run0_eq

private def box12112_21_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram675_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram675_left : Option (Grid 12) := box12112_21_gram675_leftRows.map Grid.ofRows
private theorem box12112_21_gram675_left_eq : splitChild? row12112Orientation.signs box12112_21_gram675_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram675_left := by decide +kernel

private def box12112_21_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram675_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram675_right : Option (Grid 12) := box12112_21_gram675_rightRows.map Grid.ofRows
private theorem box12112_21_gram675_right_eq : splitChild? row12112Orientation.signs box12112_21_gram675_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram675_right := by decide +kernel

private def box12112_21_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram675_left.bind (run row12112Orientation.signs 32 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b4326451403143216430421054bab563b263b372b43243914031a721432172859183b263b372936243919271a25175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_21_gram676_run0 : Option (Grid 12) := box12112_21_gram676_run0Rows.map Grid.ofRows
private theorem box12112_21_gram676_run0_eq : (box12112_21_gram675_left.bind (run row12112Orientation.signs 32 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b4326451403143216430421054bab563b263b372b43243914031a721432172859183b263b372936243919271a25175217285a194728391837183b263b37281528132)) = box12112_21_gram676_run0 := by decide +kernel

private def box12112_21_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram676_run0.bind (run row12112Orientation.signs 21 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b432))).map Grid.toRows)
private def box12112_21_gram676_run32 : Option (Grid 12) := box12112_21_gram676_run32Rows.map Grid.ofRows
private theorem box12112_21_gram676_run32_eq : (box12112_21_gram676_run0.bind (run row12112Orientation.signs 21 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b432)) = box12112_21_gram676_run32 := by decide +kernel

private theorem box12112_21_gram676_run : box12112_21_gram675_left.bind (run row12112Orientation.signs 53 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b4326451403143216430421054bab563b263b372b43243914031a721432172859183b263b372936243919271a25175217285a194728391837183b263b37281528132) = box12112_21_gram676_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b4326451403143216430421054bab563b263b372b43243914031a721432172859183b263b372936243919271a25175217285a194728391837183b263b37281528132 box12112_21_gram676_run0_eq (box12112_21_gram676_run32_eq)

def box12112_21_gram676 : Tree 12 := .close 53 0x2174426374b243b2b372b43242b16451425174314321421074ba54ba4296b1a5b563b263b372b172b4326451403143216430421054bab563b263b372b43243914031a721432172859183b263b372936243919271a25175217285a194728391837183b263b37281528132
private theorem box12112_21_gram676_checked : box12112_21_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram675_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram676_run (by decide +kernel)

private def box12112_21_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram675_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37272857521718381528132))).map Grid.toRows)
private def box12112_21_gram677_run0 : Option (Grid 12) := box12112_21_gram677_run0Rows.map Grid.ofRows
private theorem box12112_21_gram677_run0_eq : (box12112_21_gram675_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37272857521718381528132)) = box12112_21_gram677_run0 := by decide +kernel

private theorem box12112_21_gram677_run : box12112_21_gram675_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b263b37272857521718381528132) = box12112_21_gram677_run0 :=
  box12112_21_gram677_run0_eq

private def box12112_21_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram677_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram677_left : Option (Grid 12) := box12112_21_gram677_leftRows.map Grid.ofRows
private theorem box12112_21_gram677_left_eq : splitChild? row12112Orientation.signs box12112_21_gram677_run0 0 0 2 3 (71184355103728) false = box12112_21_gram677_left := by decide +kernel

private def box12112_21_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram677_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram677_right : Option (Grid 12) := box12112_21_gram677_rightRows.map Grid.ofRows
private theorem box12112_21_gram677_right_eq : splitChild? row12112Orientation.signs box12112_21_gram677_run0 0 0 2 3 (71184355103728) true = box12112_21_gram677_right := by decide +kernel

private def box12112_21_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram677_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b372b17293626532b1328132713251322130))).map Grid.toRows)
private def box12112_21_gram678_run0 : Option (Grid 12) := box12112_21_gram678_run0Rows.map Grid.ofRows
private theorem box12112_21_gram678_run0_eq : (box12112_21_gram677_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b372b17293626532b1328132713251322130)) = box12112_21_gram678_run0 := by decide +kernel

private theorem box12112_21_gram678_run : box12112_21_gram677_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b372b17293626532b1328132713251322130) = box12112_21_gram678_run0 :=
  box12112_21_gram678_run0_eq

def box12112_21_gram678 : Tree 12 := .close 20 0xb1a2a152a2b1a25151bab1a5a1949183b563b2635382b372b17293626532b1328132713251322130
private theorem box12112_21_gram678_checked : box12112_21_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram678_run (by decide +kernel)

private def box12112_21_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram677_right.bind (run row12112Orientation.signs 15 0x6194645154bab43243919183b56342539362815281326132513292712130))).map Grid.toRows)
private def box12112_21_gram679_run0 : Option (Grid 12) := box12112_21_gram679_run0Rows.map Grid.ofRows
private theorem box12112_21_gram679_run0_eq : (box12112_21_gram677_right.bind (run row12112Orientation.signs 15 0x6194645154bab43243919183b56342539362815281326132513292712130)) = box12112_21_gram679_run0 := by decide +kernel

private theorem box12112_21_gram679_run : box12112_21_gram677_right.bind (run row12112Orientation.signs 15 0x6194645154bab43243919183b56342539362815281326132513292712130) = box12112_21_gram679_run0 :=
  box12112_21_gram679_run0_eq

def box12112_21_gram679 : Tree 12 := .close 15 0x6194645154bab43243919183b56342539362815281326132513292712130
private theorem box12112_21_gram679_checked : box12112_21_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram679_run (by decide +kernel)

def box12112_21_gram677 : Tree 12 := .split 13 0xb263b372b263b372b263b372b263b37272857521718381528132 2 3 (71184355103728) box12112_21_gram678 box12112_21_gram679
private theorem box12112_21_gram677_checked : box12112_21_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram675_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram677_run box12112_21_gram677_left_eq box12112_21_gram677_right_eq box12112_21_gram678_checked box12112_21_gram679_checked

def box12112_21_gram675 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b2639362653261326032 2 8 (-127832457398718) box12112_21_gram676 box12112_21_gram677
private theorem box12112_21_gram675_checked : box12112_21_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram674_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram675_run box12112_21_gram675_left_eq box12112_21_gram675_right_eq box12112_21_gram676_checked box12112_21_gram677_checked

private def box12112_21_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram674_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_21_gram680_run0 : Option (Grid 12) := box12112_21_gram680_run0Rows.map Grid.ofRows
private theorem box12112_21_gram680_run0_eq : (box12112_21_gram674_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263916265326132)) = box12112_21_gram680_run0 := by decide +kernel

private theorem box12112_21_gram680_run : box12112_21_gram674_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37293629271b263916265326132) = box12112_21_gram680_run0 :=
  box12112_21_gram680_run0_eq

private def box12112_21_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram680_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram680_left : Option (Grid 12) := box12112_21_gram680_leftRows.map Grid.ofRows
private theorem box12112_21_gram680_left_eq : splitChild? row12112Orientation.signs box12112_21_gram680_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram680_left := by decide +kernel

private def box12112_21_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram680_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram680_right : Option (Grid 12) := box12112_21_gram680_rightRows.map Grid.ofRows
private theorem box12112_21_gram680_right_eq : splitChild? row12112Orientation.signs box12112_21_gram680_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram680_right := by decide +kernel

private def box12112_21_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram680_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a4b563b263b372b172a152b432a2b143914210b1a5b563b263b372b1729362927140317285a1949183b263b37293624391927175217285728391837183b263b37281528132))).map Grid.toRows)
private def box12112_21_gram681_run0 : Option (Grid 12) := box12112_21_gram681_run0Rows.map Grid.ofRows
private theorem box12112_21_gram681_run0_eq : (box12112_21_gram680_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a4b563b263b372b172a152b432a2b143914210b1a5b563b263b372b1729362927140317285a1949183b263b37293624391927175217285728391837183b263b37281528132)) = box12112_21_gram681_run0 := by decide +kernel

private def box12112_21_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram681_run0.bind (run row12112Orientation.signs 10 0x51a4a1b2a152a2b15461a25151bab1a4b563b263))).map Grid.toRows)
private def box12112_21_gram681_run32 : Option (Grid 12) := box12112_21_gram681_run32Rows.map Grid.ofRows
private theorem box12112_21_gram681_run32_eq : (box12112_21_gram681_run0.bind (run row12112Orientation.signs 10 0x51a4a1b2a152a2b15461a25151bab1a4b563b263)) = box12112_21_gram681_run32 := by decide +kernel

private theorem box12112_21_gram681_run : box12112_21_gram680_left.bind (run row12112Orientation.signs 42 0x51a4a1b2a152a2b15461a25151bab1a4b563b263b372b172a152b432a2b143914210b1a5b563b263b372b1729362927140317285a1949183b263b37293624391927175217285728391837183b263b37281528132) = box12112_21_gram681_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51a4a1b2a152a2b15461a25151bab1a4b563b263b372b172a152b432a2b143914210b1a5b563b263b372b1729362927140317285a1949183b263b37293624391927175217285728391837183b263b37281528132 box12112_21_gram681_run0_eq (box12112_21_gram681_run32_eq)

def box12112_21_gram681 : Tree 12 := .close 42 0x51a4a1b2a152a2b15461a25151bab1a4b563b263b372b172a152b432a2b143914210b1a5b563b263b372b1729362927140317285a1949183b263b37293624391927175217285728391837183b263b37281528132
private theorem box12112_21_gram681_checked : box12112_21_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram680_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram681_run (by decide +kernel)

private def box12112_21_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram680_right.bind (run row12112Orientation.signs 14 0xb263b3724031b263b37243917285b263b37275217285718381528132))).map Grid.toRows)
private def box12112_21_gram682_run0 : Option (Grid 12) := box12112_21_gram682_run0Rows.map Grid.ofRows
private theorem box12112_21_gram682_run0_eq : (box12112_21_gram680_right.bind (run row12112Orientation.signs 14 0xb263b3724031b263b37243917285b263b37275217285718381528132)) = box12112_21_gram682_run0 := by decide +kernel

private theorem box12112_21_gram682_run : box12112_21_gram680_right.bind (run row12112Orientation.signs 14 0xb263b3724031b263b37243917285b263b37275217285718381528132) = box12112_21_gram682_run0 :=
  box12112_21_gram682_run0_eq

private def box12112_21_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram682_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram682_left : Option (Grid 12) := box12112_21_gram682_leftRows.map Grid.ofRows
private theorem box12112_21_gram682_left_eq : splitChild? row12112Orientation.signs box12112_21_gram682_run0 0 0 2 3 (71184355103728) false = box12112_21_gram682_left := by decide +kernel

private def box12112_21_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram682_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram682_right : Option (Grid 12) := box12112_21_gram682_rightRows.map Grid.ofRows
private theorem box12112_21_gram682_right_eq : splitChild? row12112Orientation.signs box12112_21_gram682_run0 0 0 2 3 (71184355103728) true = box12112_21_gram682_right := by decide +kernel

private def box12112_21_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram682_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132613251322130))).map Grid.toRows)
private def box12112_21_gram683_run0 : Option (Grid 12) := box12112_21_gram683_run0Rows.map Grid.ofRows
private theorem box12112_21_gram683_run0_eq : (box12112_21_gram682_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132613251322130)) = box12112_21_gram683_run0 := by decide +kernel

private theorem box12112_21_gram683_run : box12112_21_gram682_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132613251322130) = box12112_21_gram683_run0 :=
  box12112_21_gram683_run0_eq

def box12112_21_gram683 : Tree 12 := .close 18 0xb172713272b1b1a5a19472837183b563b2635382b372916281526532b132613251322130
private theorem box12112_21_gram683_checked : box12112_21_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram682_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram683_run (by decide +kernel)

private def box12112_21_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram682_right.bind (run row12112Orientation.signs 32 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a19472837183b563b2634253b3729362916281526532b13281326132513292712130))).map Grid.toRows)
private def box12112_21_gram684_run0 : Option (Grid 12) := box12112_21_gram684_run0Rows.map Grid.ofRows
private theorem box12112_21_gram684_run0_eq : (box12112_21_gram682_right.bind (run row12112Orientation.signs 32 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a19472837183b563b2634253b3729362916281526532b13281326132513292712130)) = box12112_21_gram684_run0 := by decide +kernel

private def box12112_21_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram684_run0.bind (run row12112Orientation.signs 9 0xb251b541b241b521b42154ba51ba42a5b1a4))).map Grid.toRows)
private def box12112_21_gram684_run32 : Option (Grid 12) := box12112_21_gram684_run32Rows.map Grid.ofRows
private theorem box12112_21_gram684_run32_eq : (box12112_21_gram684_run0.bind (run row12112Orientation.signs 9 0xb251b541b241b521b42154ba51ba42a5b1a4)) = box12112_21_gram684_run32 := by decide +kernel

private theorem box12112_21_gram684_run : box12112_21_gram682_right.bind (run row12112Orientation.signs 41 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a19472837183b563b2634253b3729362916281526532b13281326132513292712130) = box12112_21_gram684_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a19472837183b563b2634253b3729362916281526532b13281326132513292712130 box12112_21_gram684_run0_eq (box12112_21_gram684_run32_eq)

def box12112_21_gram684 : Tree 12 := .close 41 0xb251b541b241b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a19472837183b563b2634253b3729362916281526532b13281326132513292712130
private theorem box12112_21_gram684_checked : box12112_21_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram682_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram684_run (by decide +kernel)

def box12112_21_gram682 : Tree 12 := .split 14 0xb263b3724031b263b37243917285b263b37275217285718381528132 2 3 (71184355103728) box12112_21_gram683 box12112_21_gram684
private theorem box12112_21_gram682_checked : box12112_21_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram680_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram682_run box12112_21_gram682_left_eq box12112_21_gram682_right_eq box12112_21_gram683_checked box12112_21_gram684_checked

def box12112_21_gram680 : Tree 12 := .split 12 0xb263b372b263b372b263b37293629271b263916265326132 2 8 (-127832457398718) box12112_21_gram681 box12112_21_gram682
private theorem box12112_21_gram680_checked : box12112_21_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram674_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram680_run box12112_21_gram680_left_eq box12112_21_gram680_right_eq box12112_21_gram681_checked box12112_21_gram682_checked

def box12112_21_gram674 : Tree 12 := .split 13 0x72859271752172857521728371834253b1628152813251322130 3 6 (53600824158824) box12112_21_gram675 box12112_21_gram680
private theorem box12112_21_gram674_checked : box12112_21_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram662_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram674_run box12112_21_gram674_left_eq box12112_21_gram674_right_eq box12112_21_gram675_checked box12112_21_gram680_checked

def box12112_21_gram662 : Tree 12 := .split 2 0x91727285 2 3 (64579533259247) box12112_21_gram663 box12112_21_gram674
private theorem box12112_21_gram662_checked : box12112_21_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram662_run box12112_21_gram662_left_eq box12112_21_gram662_right_eq box12112_21_gram663_checked box12112_21_gram674_checked

def box12112_21_gram654 : Tree 12 := .split 4 0x7563768351626132 2 8 (-139263774643869) box12112_21_gram655 box12112_21_gram662
theorem box12112_21_gram654_checked : box12112_21_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram654_run box12112_21_gram654_left_eq box12112_21_gram654_right_eq box12112_21_gram655_checked box12112_21_gram662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

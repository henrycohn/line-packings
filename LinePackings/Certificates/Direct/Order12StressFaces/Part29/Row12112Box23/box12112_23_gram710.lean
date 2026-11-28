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
private def box12112_23_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram680_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_23_gram710_run0 : Option (Grid 12) := box12112_23_gram710_run0Rows.map Grid.ofRows
private theorem box12112_23_gram710_run0_eq : (box12112_23_gram680_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_23_gram710_run0 := by decide +kernel

private theorem box12112_23_gram710_run : box12112_23_gram680_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_23_gram710_run0 :=
  box12112_23_gram710_run0_eq

private def box12112_23_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram710_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram710_left : Option (Grid 12) := box12112_23_gram710_leftRows.map Grid.ofRows
private theorem box12112_23_gram710_left_eq : splitChild? row12112Orientation.signs box12112_23_gram710_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram710_left := by decide +kernel

private def box12112_23_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram710_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram710_right : Option (Grid 12) := box12112_23_gram710_rightRows.map Grid.ofRows
private theorem box12112_23_gram710_right_eq : splitChild? row12112Orientation.signs box12112_23_gram710_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram710_right := by decide +kernel

private theorem box12112_23_gram711_run : box12112_23_gram710_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram710_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram710_left

private def box12112_23_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram710_left 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram711_left : Option (Grid 12) := box12112_23_gram711_leftRows.map Grid.ofRows
private theorem box12112_23_gram711_left_eq : splitChild? row12112Orientation.signs box12112_23_gram710_left 0 0 2 3 (64852635595347) false = box12112_23_gram711_left := by decide +kernel

private def box12112_23_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram710_left 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram711_right : Option (Grid 12) := box12112_23_gram711_rightRows.map Grid.ofRows
private theorem box12112_23_gram711_right_eq : splitChild? row12112Orientation.signs box12112_23_gram710_left 0 0 2 3 (64852635595347) true = box12112_23_gram711_right := by decide +kernel

private def box12112_23_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram711_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b1628152813251322130))).map Grid.toRows)
private def box12112_23_gram712_run0 : Option (Grid 12) := box12112_23_gram712_run0Rows.map Grid.ofRows
private theorem box12112_23_gram712_run0_eq : (box12112_23_gram711_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b1628152813251322130)) = box12112_23_gram712_run0 := by decide +kernel

private theorem box12112_23_gram712_run : box12112_23_gram711_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b1628152813251322130) = box12112_23_gram712_run0 :=
  box12112_23_gram712_run0_eq

private def box12112_23_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram712_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram712_left : Option (Grid 12) := box12112_23_gram712_leftRows.map Grid.ofRows
private theorem box12112_23_gram712_left_eq : splitChild? row12112Orientation.signs box12112_23_gram712_run0 0 0 3 6 (54350821577073) false = box12112_23_gram712_left := by decide +kernel

private def box12112_23_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram712_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram712_right : Option (Grid 12) := box12112_23_gram712_rightRows.map Grid.ofRows
private theorem box12112_23_gram712_right_eq : splitChild? row12112Orientation.signs box12112_23_gram712_run0 0 0 3 6 (54350821577073) true = box12112_23_gram712_right := by decide +kernel

private def box12112_23_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram712_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132))).map Grid.toRows)
private def box12112_23_gram713_run0 : Option (Grid 12) := box12112_23_gram713_run0Rows.map Grid.ofRows
private theorem box12112_23_gram713_run0_eq : (box12112_23_gram712_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132)) = box12112_23_gram713_run0 := by decide +kernel

private theorem box12112_23_gram713_run : box12112_23_gram712_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132) = box12112_23_gram713_run0 :=
  box12112_23_gram713_run0_eq

def box12112_23_gram713 : Tree 12 := .close 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b132
private theorem box12112_23_gram713_checked : box12112_23_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram713_run (by decide +kernel)

private def box12112_23_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram712_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_23_gram714_run0 : Option (Grid 12) := box12112_23_gram714_run0Rows.map Grid.ofRows
private theorem box12112_23_gram714_run0_eq : (box12112_23_gram712_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_23_gram714_run0 := by decide +kernel

private theorem box12112_23_gram714_run : box12112_23_gram712_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_23_gram714_run0 :=
  box12112_23_gram714_run0_eq

private def box12112_23_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram714_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram714_left : Option (Grid 12) := box12112_23_gram714_leftRows.map Grid.ofRows
private theorem box12112_23_gram714_left_eq : splitChild? row12112Orientation.signs box12112_23_gram714_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram714_left := by decide +kernel

private def box12112_23_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram714_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram714_right : Option (Grid 12) := box12112_23_gram714_rightRows.map Grid.ofRows
private theorem box12112_23_gram714_right_eq : splitChild? row12112Orientation.signs box12112_23_gram714_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram714_right := by decide +kernel

private def box12112_23_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram714_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram715_run0 : Option (Grid 12) := box12112_23_gram715_run0Rows.map Grid.ofRows
private theorem box12112_23_gram715_run0_eq : (box12112_23_gram714_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram715_run0 := by decide +kernel

private theorem box12112_23_gram715_run : box12112_23_gram714_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram715_run0 :=
  box12112_23_gram715_run0_eq

def box12112_23_gram715 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram715_checked : box12112_23_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram714_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram715_run (by decide +kernel)

private def box12112_23_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram714_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285b263))).map Grid.toRows)
private def box12112_23_gram716_run0 : Option (Grid 12) := box12112_23_gram716_run0Rows.map Grid.ofRows
private theorem box12112_23_gram716_run0_eq : (box12112_23_gram714_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285b263)) = box12112_23_gram716_run0 := by decide +kernel

private theorem box12112_23_gram716_run : box12112_23_gram714_right.bind (run row12112Orientation.signs 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285b263) = box12112_23_gram716_run0 :=
  box12112_23_gram716_run0_eq

def box12112_23_gram716 : Tree 12 := .close 29 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285b263
private theorem box12112_23_gram716_checked : box12112_23_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram716_run (by decide +kernel)

def box12112_23_gram714 : Tree 12 := .split 2 0x65326132 2 8 (-151290085734444) box12112_23_gram715 box12112_23_gram716
private theorem box12112_23_gram714_checked : box12112_23_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram714_run box12112_23_gram714_left_eq box12112_23_gram714_right_eq box12112_23_gram715_checked box12112_23_gram716_checked

def box12112_23_gram712 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b3727285b263b372927175217285752172837183b263b1628152813251322130 3 6 (54350821577073) box12112_23_gram713 box12112_23_gram714
private theorem box12112_23_gram712_checked : box12112_23_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram711_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram712_run box12112_23_gram712_left_eq box12112_23_gram712_right_eq box12112_23_gram713_checked box12112_23_gram714_checked

private def box12112_23_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram711_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram717_run0 : Option (Grid 12) := box12112_23_gram717_run0Rows.map Grid.ofRows
private theorem box12112_23_gram717_run0_eq : (box12112_23_gram711_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram717_run0 := by decide +kernel

private theorem box12112_23_gram717_run : box12112_23_gram711_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram717_run0 :=
  box12112_23_gram717_run0_eq

def box12112_23_gram717 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram717_checked : box12112_23_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram711_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram717_run (by decide +kernel)

def box12112_23_gram711 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram712 box12112_23_gram717
private theorem box12112_23_gram711_checked : box12112_23_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram710_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram711_run box12112_23_gram711_left_eq box12112_23_gram711_right_eq box12112_23_gram712_checked box12112_23_gram717_checked

private def box12112_23_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram710_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_23_gram718_run0 : Option (Grid 12) := box12112_23_gram718_run0Rows.map Grid.ofRows
private theorem box12112_23_gram718_run0_eq : (box12112_23_gram710_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_23_gram718_run0 := by decide +kernel

private theorem box12112_23_gram718_run : box12112_23_gram710_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_23_gram718_run0 :=
  box12112_23_gram718_run0_eq

private def box12112_23_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram718_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram718_left : Option (Grid 12) := box12112_23_gram718_leftRows.map Grid.ofRows
private theorem box12112_23_gram718_left_eq : splitChild? row12112Orientation.signs box12112_23_gram718_run0 0 0 2 3 (64852635595347) false = box12112_23_gram718_left := by decide +kernel

private def box12112_23_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram718_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram718_right : Option (Grid 12) := box12112_23_gram718_rightRows.map Grid.ofRows
private theorem box12112_23_gram718_right_eq : splitChild? row12112Orientation.signs box12112_23_gram718_run0 0 0 2 3 (64852635595347) true = box12112_23_gram718_right := by decide +kernel

private def box12112_23_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram718_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130))).map Grid.toRows)
private def box12112_23_gram719_run0 : Option (Grid 12) := box12112_23_gram719_run0Rows.map Grid.ofRows
private theorem box12112_23_gram719_run0_eq : (box12112_23_gram718_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130)) = box12112_23_gram719_run0 := by decide +kernel

private theorem box12112_23_gram719_run : box12112_23_gram718_left.bind (run row12112Orientation.signs 5 0x7283b162513292712130) = box12112_23_gram719_run0 :=
  box12112_23_gram719_run0_eq

private def box12112_23_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram719_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram719_left : Option (Grid 12) := box12112_23_gram719_leftRows.map Grid.ofRows
private theorem box12112_23_gram719_left_eq : splitChild? row12112Orientation.signs box12112_23_gram719_run0 0 0 3 6 (54350821577073) false = box12112_23_gram719_left := by decide +kernel

private def box12112_23_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram719_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram719_right : Option (Grid 12) := box12112_23_gram719_rightRows.map Grid.ofRows
private theorem box12112_23_gram719_right_eq : splitChild? row12112Orientation.signs box12112_23_gram719_run0 0 0 3 6 (54350821577073) true = box12112_23_gram719_right := by decide +kernel

private def box12112_23_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram719_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857563b263a1947683916265326132))).map Grid.toRows)
private def box12112_23_gram720_run0 : Option (Grid 12) := box12112_23_gram720_run0Rows.map Grid.ofRows
private theorem box12112_23_gram720_run0_eq : (box12112_23_gram719_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857563b263a1947683916265326132)) = box12112_23_gram720_run0 := by decide +kernel

private theorem box12112_23_gram720_run : box12112_23_gram719_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b37272857563b263a1947683916265326132) = box12112_23_gram720_run0 :=
  box12112_23_gram720_run0_eq

private def box12112_23_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram720_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram720_left : Option (Grid 12) := box12112_23_gram720_leftRows.map Grid.ofRows
private theorem box12112_23_gram720_left_eq : splitChild? row12112Orientation.signs box12112_23_gram720_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram720_left := by decide +kernel

private def box12112_23_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram720_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram720_right : Option (Grid 12) := box12112_23_gram720_rightRows.map Grid.ofRows
private theorem box12112_23_gram720_right_eq : splitChild? row12112Orientation.signs box12112_23_gram720_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram720_right := by decide +kernel

private def box12112_23_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram720_left.bind (run row12112Orientation.signs 28 0xb263b3727285b263b37275217285b263b372713275217285b263b372713275217285b263b372713275217285b263b3727521713272857283))).map Grid.toRows)
private def box12112_23_gram721_run0 : Option (Grid 12) := box12112_23_gram721_run0Rows.map Grid.ofRows
private theorem box12112_23_gram721_run0_eq : (box12112_23_gram720_left.bind (run row12112Orientation.signs 28 0xb263b3727285b263b37275217285b263b372713275217285b263b372713275217285b263b372713275217285b263b3727521713272857283)) = box12112_23_gram721_run0 := by decide +kernel

private theorem box12112_23_gram721_run : box12112_23_gram720_left.bind (run row12112Orientation.signs 28 0xb263b3727285b263b37275217285b263b372713275217285b263b372713275217285b263b372713275217285b263b3727521713272857283) = box12112_23_gram721_run0 :=
  box12112_23_gram721_run0_eq

private def box12112_23_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram721_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram721_left : Option (Grid 12) := box12112_23_gram721_leftRows.map Grid.ofRows
private theorem box12112_23_gram721_left_eq : splitChild? row12112Orientation.signs box12112_23_gram721_run0 0 0 2 3 (58384166913199) false = box12112_23_gram721_left := by decide +kernel

private def box12112_23_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram721_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram721_right : Option (Grid 12) := box12112_23_gram721_rightRows.map Grid.ofRows
private theorem box12112_23_gram721_right_eq : splitChild? row12112Orientation.signs box12112_23_gram721_run0 0 0 2 3 (58384166913199) true = box12112_23_gram721_right := by decide +kernel

private def box12112_23_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram721_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263916265327132613251322130))).map Grid.toRows)
private def box12112_23_gram722_run0 : Option (Grid 12) := box12112_23_gram722_run0Rows.map Grid.ofRows
private theorem box12112_23_gram722_run0_eq : (box12112_23_gram721_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263916265327132613251322130)) = box12112_23_gram722_run0 := by decide +kernel

private theorem box12112_23_gram722_run : box12112_23_gram721_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947283b563b263916265327132613251322130) = box12112_23_gram722_run0 :=
  box12112_23_gram722_run0_eq

def box12112_23_gram722 : Tree 12 := .close 12 0x21b7b1a5a1947283b563b263916265327132613251322130
private theorem box12112_23_gram722_checked : box12112_23_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram722_run (by decide +kernel)

private def box12112_23_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram721_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_23_gram723_run0 : Option (Grid 12) := box12112_23_gram723_run0Rows.map Grid.ofRows
private theorem box12112_23_gram723_run0_eq : (box12112_23_gram721_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130)) = box12112_23_gram723_run0 := by decide +kernel

private theorem box12112_23_gram723_run : box12112_23_gram721_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b563b37293626532b132813251322130) = box12112_23_gram723_run0 :=
  box12112_23_gram723_run0_eq

def box12112_23_gram723 : Tree 12 := .close 12 0x51bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_23_gram723_checked : box12112_23_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram723_run (by decide +kernel)

def box12112_23_gram721 : Tree 12 := .split 28 0xb263b3727285b263b37275217285b263b372713275217285b263b372713275217285b263b372713275217285b263b3727521713272857283 2 3 (58384166913199) box12112_23_gram722 box12112_23_gram723
private theorem box12112_23_gram721_checked : box12112_23_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram720_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram721_run box12112_23_gram721_left_eq box12112_23_gram721_right_eq box12112_23_gram722_checked box12112_23_gram723_checked

private def box12112_23_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram720_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a1526532b13251324251a2b8549695865386a8b5b873b863b563b263b3728632653242857283b2635382b3728652))).map Grid.toRows)
private def box12112_23_gram724_run0 : Option (Grid 12) := box12112_23_gram724_run0Rows.map Grid.ofRows
private theorem box12112_23_gram724_run0_eq : (box12112_23_gram720_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a1526532b13251324251a2b8549695865386a8b5b873b863b563b263b3728632653242857283b2635382b3728652)) = box12112_23_gram724_run0 := by decide +kernel

private def box12112_23_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram724_run0.bind (run row12112Orientation.signs 8 0xa154a1b2a1525432b132a2b142b15461))).map Grid.toRows)
private def box12112_23_gram724_run32 : Option (Grid 12) := box12112_23_gram724_run32Rows.map Grid.ofRows
private theorem box12112_23_gram724_run32_eq : (box12112_23_gram724_run0.bind (run row12112Orientation.signs 8 0xa154a1b2a1525432b132a2b142b15461)) = box12112_23_gram724_run32 := by decide +kernel

private theorem box12112_23_gram724_run : box12112_23_gram720_right.bind (run row12112Orientation.signs 40 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a1526532b13251324251a2b8549695865386a8b5b873b863b563b263b3728632653242857283b2635382b3728652) = box12112_23_gram724_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a1526532b13251324251a2b8549695865386a8b5b873b863b563b263b3728632653242857283b2635382b3728652 box12112_23_gram724_run0_eq (box12112_23_gram724_run32_eq)

def box12112_23_gram724 : Tree 12 := .close 40 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a1526532b13251324251a2b8549695865386a8b5b873b863b563b263b3728632653242857283b2635382b3728652
private theorem box12112_23_gram724_checked : box12112_23_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram720_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram724_run (by decide +kernel)

def box12112_23_gram720 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b37272857563b263a1947683916265326132 2 8 (-128517674419538) box12112_23_gram721 box12112_23_gram724
private theorem box12112_23_gram720_checked : box12112_23_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram719_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram720_run box12112_23_gram720_left_eq box12112_23_gram720_right_eq box12112_23_gram721_checked box12112_23_gram724_checked

private def box12112_23_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram719_right.bind (run row12112Orientation.signs 12 0x72857563b2637263b3727285a19476837563b26391626132))).map Grid.toRows)
private def box12112_23_gram725_run0 : Option (Grid 12) := box12112_23_gram725_run0Rows.map Grid.ofRows
private theorem box12112_23_gram725_run0_eq : (box12112_23_gram719_right.bind (run row12112Orientation.signs 12 0x72857563b2637263b3727285a19476837563b26391626132)) = box12112_23_gram725_run0 := by decide +kernel

private theorem box12112_23_gram725_run : box12112_23_gram719_right.bind (run row12112Orientation.signs 12 0x72857563b2637263b3727285a19476837563b26391626132) = box12112_23_gram725_run0 :=
  box12112_23_gram725_run0_eq

private def box12112_23_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram725_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram725_left : Option (Grid 12) := box12112_23_gram725_leftRows.map Grid.ofRows
private theorem box12112_23_gram725_left_eq : splitChild? row12112Orientation.signs box12112_23_gram725_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram725_left := by decide +kernel

private def box12112_23_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram725_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram725_right : Option (Grid 12) := box12112_23_gram725_rightRows.map Grid.ofRows
private theorem box12112_23_gram725_right_eq : splitChild? row12112Orientation.signs box12112_23_gram725_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram725_right := by decide +kernel

private def box12112_23_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram725_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b263b3727521713272857283))).map Grid.toRows)
private def box12112_23_gram726_run0 : Option (Grid 12) := box12112_23_gram726_run0Rows.map Grid.ofRows
private theorem box12112_23_gram726_run0_eq : (box12112_23_gram725_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b263b3727521713272857283)) = box12112_23_gram726_run0 := by decide +kernel

private theorem box12112_23_gram726_run : box12112_23_gram725_left.bind (run row12112Orientation.signs 16 0xb263b3727285b263b3727521b263b37271327285b263b3727521713272857283) = box12112_23_gram726_run0 :=
  box12112_23_gram726_run0_eq

private def box12112_23_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram726_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram726_left : Option (Grid 12) := box12112_23_gram726_leftRows.map Grid.ofRows
private theorem box12112_23_gram726_left_eq : splitChild? row12112Orientation.signs box12112_23_gram726_run0 0 0 2 3 (58384166913199) false = box12112_23_gram726_left := by decide +kernel

private def box12112_23_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram726_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram726_right : Option (Grid 12) := box12112_23_gram726_rightRows.map Grid.ofRows
private theorem box12112_23_gram726_right_eq : splitChild? row12112Orientation.signs box12112_23_gram726_run0 0 0 2 3 (58384166913199) true = box12112_23_gram726_right := by decide +kernel

private def box12112_23_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram726_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_23_gram727_run0 : Option (Grid 12) := box12112_23_gram727_run0Rows.map Grid.ofRows
private theorem box12112_23_gram727_run0_eq : (box12112_23_gram726_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563b37291626532b132613251322130)) = box12112_23_gram727_run0 := by decide +kernel

private theorem box12112_23_gram727_run : box12112_23_gram726_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563b37291626532b132613251322130) = box12112_23_gram727_run0 :=
  box12112_23_gram727_run0_eq

def box12112_23_gram727 : Tree 12 := .close 10 0xb1a5a194b563b37291626532b132613251322130
private theorem box12112_23_gram727_checked : box12112_23_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram726_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram727_run (by decide +kernel)

private def box12112_23_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram726_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_23_gram728_run0 : Option (Grid 12) := box12112_23_gram728_run0Rows.map Grid.ofRows
private theorem box12112_23_gram728_run0_eq : (box12112_23_gram726_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130)) = box12112_23_gram728_run0 := by decide +kernel

private theorem box12112_23_gram728_run : box12112_23_gram726_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130) = box12112_23_gram728_run0 :=
  box12112_23_gram728_run0_eq

def box12112_23_gram728 : Tree 12 := .close 11 0x51bab1a5a194b563b37291626532b132613251322130
private theorem box12112_23_gram728_checked : box12112_23_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram726_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram728_run (by decide +kernel)

def box12112_23_gram726 : Tree 12 := .split 16 0xb263b3727285b263b3727521b263b37271327285b263b3727521713272857283 2 3 (58384166913199) box12112_23_gram727 box12112_23_gram728
private theorem box12112_23_gram726_checked : box12112_23_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram725_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram726_run box12112_23_gram726_left_eq box12112_23_gram726_right_eq box12112_23_gram727_checked box12112_23_gram728_checked

private def box12112_23_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram725_right.bind (run row12112Orientation.signs 15 0x217371b272b1b1a5b563b263b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_23_gram729_run0 : Option (Grid 12) := box12112_23_gram729_run0Rows.map Grid.ofRows
private theorem box12112_23_gram729_run0_eq : (box12112_23_gram725_right.bind (run row12112Orientation.signs 15 0x217371b272b1b1a5b563b263b372b1726532713251327283b2635382b372)) = box12112_23_gram729_run0 := by decide +kernel

private theorem box12112_23_gram729_run : box12112_23_gram725_right.bind (run row12112Orientation.signs 15 0x217371b272b1b1a5b563b263b372b1726532713251327283b2635382b372) = box12112_23_gram729_run0 :=
  box12112_23_gram729_run0_eq

def box12112_23_gram729 : Tree 12 := .close 15 0x217371b272b1b1a5b563b263b372b1726532713251327283b2635382b372
private theorem box12112_23_gram729_checked : box12112_23_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram725_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram729_run (by decide +kernel)

def box12112_23_gram725 : Tree 12 := .split 12 0x72857563b2637263b3727285a19476837563b26391626132 2 8 (-128517674419538) box12112_23_gram726 box12112_23_gram729
private theorem box12112_23_gram725_checked : box12112_23_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram719_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram725_run box12112_23_gram725_left_eq box12112_23_gram725_right_eq box12112_23_gram726_checked box12112_23_gram729_checked

def box12112_23_gram719 : Tree 12 := .split 5 0x7283b162513292712130 3 6 (54350821577073) box12112_23_gram720 box12112_23_gram725
private theorem box12112_23_gram719_checked : box12112_23_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram718_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram719_run box12112_23_gram719_left_eq box12112_23_gram719_right_eq box12112_23_gram720_checked box12112_23_gram725_checked

private def box12112_23_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram718_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_23_gram730_run0 : Option (Grid 12) := box12112_23_gram730_run0Rows.map Grid.ofRows
private theorem box12112_23_gram730_run0_eq : (box12112_23_gram718_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130)) = box12112_23_gram730_run0 := by decide +kernel

private theorem box12112_23_gram730_run : box12112_23_gram718_right.bind (run row12112Orientation.signs 12 0x7285752172857521728371834253b1628152813251322130) = box12112_23_gram730_run0 :=
  box12112_23_gram730_run0_eq

private def box12112_23_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram730_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram730_left : Option (Grid 12) := box12112_23_gram730_leftRows.map Grid.ofRows
private theorem box12112_23_gram730_left_eq : splitChild? row12112Orientation.signs box12112_23_gram730_run0 0 0 3 6 (54350821577073) false = box12112_23_gram730_left := by decide +kernel

private def box12112_23_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram730_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram730_right : Option (Grid 12) := box12112_23_gram730_rightRows.map Grid.ofRows
private theorem box12112_23_gram730_right_eq : splitChild? row12112Orientation.signs box12112_23_gram730_run0 0 0 3 6 (54350821577073) true = box12112_23_gram730_right := by decide +kernel

private def box12112_23_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram730_left.bind (run row12112Orientation.signs 6 0xb26342109362927165326032))).map Grid.toRows)
private def box12112_23_gram731_run0 : Option (Grid 12) := box12112_23_gram731_run0Rows.map Grid.ofRows
private theorem box12112_23_gram731_run0_eq : (box12112_23_gram730_left.bind (run row12112Orientation.signs 6 0xb26342109362927165326032)) = box12112_23_gram731_run0 := by decide +kernel

private theorem box12112_23_gram731_run : box12112_23_gram730_left.bind (run row12112Orientation.signs 6 0xb26342109362927165326032) = box12112_23_gram731_run0 :=
  box12112_23_gram731_run0_eq

private def box12112_23_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram731_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram731_left : Option (Grid 12) := box12112_23_gram731_leftRows.map Grid.ofRows
private theorem box12112_23_gram731_left_eq : splitChild? row12112Orientation.signs box12112_23_gram731_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram731_left := by decide +kernel

private def box12112_23_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram731_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram731_right : Option (Grid 12) := box12112_23_gram731_rightRows.map Grid.ofRows
private theorem box12112_23_gram731_right_eq : splitChild? row12112Orientation.signs box12112_23_gram731_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram731_right := by decide +kernel

private def box12112_23_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram731_left.bind (run row12112Orientation.signs 31 0xb241b42142636453b172b4324251432154ba4296b563b372b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132))).map Grid.toRows)
private def box12112_23_gram732_run0 : Option (Grid 12) := box12112_23_gram732_run0Rows.map Grid.ofRows
private theorem box12112_23_gram732_run0_eq : (box12112_23_gram731_left.bind (run row12112Orientation.signs 31 0xb241b42142636453b172b4324251432154ba4296b563b372b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132)) = box12112_23_gram732_run0 := by decide +kernel

private theorem box12112_23_gram732_run : box12112_23_gram731_left.bind (run row12112Orientation.signs 31 0xb241b42142636453b172b4324251432154ba4296b563b372b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132) = box12112_23_gram732_run0 :=
  box12112_23_gram732_run0_eq

def box12112_23_gram732 : Tree 12 := .close 31 0xb241b42142636453b172b4324251432154ba4296b563b372b432432164304210b263b372403143217285b263b37243917521728572839183b263b3728132
private theorem box12112_23_gram732_checked : box12112_23_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram731_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram732_run (by decide +kernel)

private def box12112_23_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram731_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391728591839362927175219183718381528132))).map Grid.toRows)
private def box12112_23_gram733_run0 : Option (Grid 12) := box12112_23_gram733_run0Rows.map Grid.ofRows
private theorem box12112_23_gram733_run0_eq : (box12112_23_gram731_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391728591839362927175219183718381528132)) = box12112_23_gram733_run0 := by decide +kernel

private theorem box12112_23_gram733_run : box12112_23_gram731_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391728591839362927175219183718381528132) = box12112_23_gram733_run0 :=
  box12112_23_gram733_run0_eq

private def box12112_23_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram733_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram733_left : Option (Grid 12) := box12112_23_gram733_leftRows.map Grid.ofRows
private theorem box12112_23_gram733_left_eq : splitChild? row12112Orientation.signs box12112_23_gram733_run0 0 0 2 3 (71321104277495) false = box12112_23_gram733_left := by decide +kernel

private def box12112_23_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram733_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram733_right : Option (Grid 12) := box12112_23_gram733_rightRows.map Grid.ofRows
private theorem box12112_23_gram733_right_eq : splitChild? row12112Orientation.signs box12112_23_gram733_run0 0 0 2 3 (71321104277495) true = box12112_23_gram733_right := by decide +kernel

private def box12112_23_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram733_left.bind (run row12112Orientation.signs 29 0xb1a5a1949183b563a982b372b172653271325132a2b19261a251b321b1a5a1947283b563b2635382b372936291626532b1328132613251322130))).map Grid.toRows)
private def box12112_23_gram734_run0 : Option (Grid 12) := box12112_23_gram734_run0Rows.map Grid.ofRows
private theorem box12112_23_gram734_run0_eq : (box12112_23_gram733_left.bind (run row12112Orientation.signs 29 0xb1a5a1949183b563a982b372b172653271325132a2b19261a251b321b1a5a1947283b563b2635382b372936291626532b1328132613251322130)) = box12112_23_gram734_run0 := by decide +kernel

private theorem box12112_23_gram734_run : box12112_23_gram733_left.bind (run row12112Orientation.signs 29 0xb1a5a1949183b563a982b372b172653271325132a2b19261a251b321b1a5a1947283b563b2635382b372936291626532b1328132613251322130) = box12112_23_gram734_run0 :=
  box12112_23_gram734_run0_eq

def box12112_23_gram734 : Tree 12 := .close 29 0xb1a5a1949183b563a982b372b172653271325132a2b19261a251b321b1a5a1947283b563b2635382b372936291626532b1328132613251322130
private theorem box12112_23_gram734_checked : box12112_23_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram734_run (by decide +kernel)

private def box12112_23_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram733_right.bind (run row12112Orientation.signs 32 0x6194643242b1436164514351425154bab1a5b563b263b372b172b4324391546142107285a194728391837183b2634253b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_23_gram735_run0 : Option (Grid 12) := box12112_23_gram735_run0Rows.map Grid.ofRows
private theorem box12112_23_gram735_run0_eq : (box12112_23_gram733_right.bind (run row12112Orientation.signs 32 0x6194643242b1436164514351425154bab1a5b563b263b372b172b4324391546142107285a194728391837183b2634253b372936281526532813261325132927175212130)) = box12112_23_gram735_run0 := by decide +kernel

private def box12112_23_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram735_run0.bind (run row12112Orientation.signs 2 0x61946432))).map Grid.toRows)
private def box12112_23_gram735_run32 : Option (Grid 12) := box12112_23_gram735_run32Rows.map Grid.ofRows
private theorem box12112_23_gram735_run32_eq : (box12112_23_gram735_run0.bind (run row12112Orientation.signs 2 0x61946432)) = box12112_23_gram735_run32 := by decide +kernel

private theorem box12112_23_gram735_run : box12112_23_gram733_right.bind (run row12112Orientation.signs 34 0x6194643242b1436164514351425154bab1a5b563b263b372b172b4324391546142107285a194728391837183b2634253b372936281526532813261325132927175212130) = box12112_23_gram735_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6194643242b1436164514351425154bab1a5b563b263b372b172b4324391546142107285a194728391837183b2634253b372936281526532813261325132927175212130 box12112_23_gram735_run0_eq (box12112_23_gram735_run32_eq)

def box12112_23_gram735 : Tree 12 := .close 34 0x6194643242b1436164514351425154bab1a5b563b263b372b172b4324391546142107285a194728391837183b2634253b372936281526532813261325132927175212130
private theorem box12112_23_gram735_checked : box12112_23_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram733_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram735_run (by decide +kernel)

def box12112_23_gram733 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724391728591839362927175219183718381528132 2 3 (71321104277495) box12112_23_gram734 box12112_23_gram735
private theorem box12112_23_gram733_checked : box12112_23_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram731_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram733_run box12112_23_gram733_left_eq box12112_23_gram733_right_eq box12112_23_gram734_checked box12112_23_gram735_checked

def box12112_23_gram731 : Tree 12 := .split 6 0xb26342109362927165326032 2 8 (-128517674419538) box12112_23_gram732 box12112_23_gram733
private theorem box12112_23_gram731_checked : box12112_23_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram731_run box12112_23_gram731_left_eq box12112_23_gram731_right_eq box12112_23_gram732_checked box12112_23_gram733_checked

private def box12112_23_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram730_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b26393629271653261326032))).map Grid.toRows)
private def box12112_23_gram736_run0 : Option (Grid 12) := box12112_23_gram736_run0Rows.map Grid.ofRows
private theorem box12112_23_gram736_run0_eq : (box12112_23_gram730_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b26393629271653261326032)) = box12112_23_gram736_run0 := by decide +kernel

private theorem box12112_23_gram736_run : box12112_23_gram730_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b26393629271653261326032) = box12112_23_gram736_run0 :=
  box12112_23_gram736_run0_eq

private def box12112_23_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram736_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram736_left : Option (Grid 12) := box12112_23_gram736_leftRows.map Grid.ofRows
private theorem box12112_23_gram736_left_eq : splitChild? row12112Orientation.signs box12112_23_gram736_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram736_left := by decide +kernel

private def box12112_23_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram736_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram736_right : Option (Grid 12) := box12112_23_gram736_rightRows.map Grid.ofRows
private theorem box12112_23_gram736_right_eq : splitChild? row12112Orientation.signs box12112_23_gram736_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram736_right := by decide +kernel

private def box12112_23_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram736_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b2639582b3729362b43243919271643042109183b263b3724031b263b37293624391927172859183b263b3729362927175217285728391837183b263b37281528132))).map Grid.toRows)
private def box12112_23_gram737_run0 : Option (Grid 12) := box12112_23_gram737_run0Rows.map Grid.ofRows
private theorem box12112_23_gram737_run0_eq : (box12112_23_gram736_left.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b2639582b3729362b43243919271643042109183b263b3724031b263b37293624391927172859183b263b3729362927175217285728391837183b263b37281528132)) = box12112_23_gram737_run0 := by decide +kernel

private def box12112_23_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b263))).map Grid.toRows)
private def box12112_23_gram737_run32 : Option (Grid 12) := box12112_23_gram737_run32Rows.map Grid.ofRows
private theorem box12112_23_gram737_run32_eq : (box12112_23_gram737_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b263)) = box12112_23_gram737_run32 := by decide +kernel

private def box12112_23_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram737_run32.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_23_gram737_run64 : Option (Grid 12) := box12112_23_gram737_run64Rows.map Grid.ofRows
private theorem box12112_23_gram737_run64_eq : (box12112_23_gram737_run32.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_23_gram737_run64 := by decide +kernel

private theorem box12112_23_gram737_run : box12112_23_gram736_left.bind (run row12112Orientation.signs 65 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b2639582b3729362b43243919271643042109183b263b3724031b263b37293624391927172859183b263b3729362927175217285728391837183b263b37281528132) = box12112_23_gram737_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b2639582b3729362b43243919271643042109183b263b3724031b263b37293624391927172859183b263b3729362927175217285728391837183b263b37281528132 box12112_23_gram737_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b263 box12112_23_gram737_run32_eq (box12112_23_gram737_run64_eq))

def box12112_23_gram737 : Tree 12 := .close 65 0xb1a5a1b4b1a4a194b1649164a954a1546154b463b372b172b43264514321421054ba4296b563b263b372b43264514031432154ba4296b4324391645154bab563b2639582b3729362b43243919271643042109183b263b3724031b263b37293624391927172859183b263b3729362927175217285728391837183b263b37281528132
private theorem box12112_23_gram737_checked : box12112_23_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram737_run (by decide +kernel)

private def box12112_23_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram736_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_23_gram738_run0 : Option (Grid 12) := box12112_23_gram738_run0Rows.map Grid.ofRows
private theorem box12112_23_gram738_run0_eq : (box12112_23_gram736_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_23_gram738_run0 := by decide +kernel

private theorem box12112_23_gram738_run : box12112_23_gram736_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_23_gram738_run0 :=
  box12112_23_gram738_run0_eq

private def box12112_23_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram738_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram738_left : Option (Grid 12) := box12112_23_gram738_leftRows.map Grid.ofRows
private theorem box12112_23_gram738_left_eq : splitChild? row12112Orientation.signs box12112_23_gram738_run0 0 0 2 3 (71321104277495) false = box12112_23_gram738_left := by decide +kernel

private def box12112_23_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram738_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram738_right : Option (Grid 12) := box12112_23_gram738_rightRows.map Grid.ofRows
private theorem box12112_23_gram738_right_eq : splitChild? row12112Orientation.signs box12112_23_gram738_run0 0 0 2 3 (71321104277495) true = box12112_23_gram738_right := by decide +kernel

private def box12112_23_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram738_left.bind (run row12112Orientation.signs 28 0xb1a4b172a152b43271325132a2b14391b3214210b1a5a1947283b563b26342535382b372b172936291626532b13271326132513292712130))).map Grid.toRows)
private def box12112_23_gram739_run0 : Option (Grid 12) := box12112_23_gram739_run0Rows.map Grid.ofRows
private theorem box12112_23_gram739_run0_eq : (box12112_23_gram738_left.bind (run row12112Orientation.signs 28 0xb1a4b172a152b43271325132a2b14391b3214210b1a5a1947283b563b26342535382b372b172936291626532b13271326132513292712130)) = box12112_23_gram739_run0 := by decide +kernel

private theorem box12112_23_gram739_run : box12112_23_gram738_left.bind (run row12112Orientation.signs 28 0xb1a4b172a152b43271325132a2b14391b3214210b1a5a1947283b563b26342535382b372b172936291626532b13271326132513292712130) = box12112_23_gram739_run0 :=
  box12112_23_gram739_run0_eq

def box12112_23_gram739 : Tree 12 := .close 28 0xb1a4b172a152b43271325132a2b14391b3214210b1a5a1947283b563b26342535382b372b172936291626532b13271326132513292712130
private theorem box12112_23_gram739_checked : box12112_23_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram738_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram739_run (by decide +kernel)

private def box12112_23_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram738_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b432a2b14321b1a57285b563b2634253b372b172439192715461a251752142107285a19472837183b263b37291628152653281326132513275212130))).map Grid.toRows)
private def box12112_23_gram740_run0 : Option (Grid 12) := box12112_23_gram740_run0Rows.map Grid.ofRows
private theorem box12112_23_gram740_run0_eq : (box12112_23_gram738_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b432a2b14321b1a57285b563b2634253b372b172439192715461a251752142107285a19472837183b263b37291628152653281326132513275212130)) = box12112_23_gram740_run0 := by decide +kernel

private def box12112_23_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram740_run0.bind (run row12112Orientation.signs 3 0xb1a4a194a982))).map Grid.toRows)
private def box12112_23_gram740_run32 : Option (Grid 12) := box12112_23_gram740_run32Rows.map Grid.ofRows
private theorem box12112_23_gram740_run32_eq : (box12112_23_gram740_run0.bind (run row12112Orientation.signs 3 0xb1a4a194a982)) = box12112_23_gram740_run32 := by decide +kernel

private theorem box12112_23_gram740_run : box12112_23_gram738_right.bind (run row12112Orientation.signs 35 0xb1a4a194a982b172a152b432a2b14321b1a57285b563b2634253b372b172439192715461a251752142107285a19472837183b263b37291628152653281326132513275212130) = box12112_23_gram740_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a194a982b172a152b432a2b14321b1a57285b563b2634253b372b172439192715461a251752142107285a19472837183b263b37291628152653281326132513275212130 box12112_23_gram740_run0_eq (box12112_23_gram740_run32_eq)

def box12112_23_gram740 : Tree 12 := .close 35 0xb1a4a194a982b172a152b432a2b14321b1a57285b563b2634253b372b172439192715461a251752142107285a19472837183b263b37291628152653281326132513275212130
private theorem box12112_23_gram740_checked : box12112_23_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram738_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram740_run (by decide +kernel)

def box12112_23_gram738 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (71321104277495) box12112_23_gram739 box12112_23_gram740
private theorem box12112_23_gram738_checked : box12112_23_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram736_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram738_run box12112_23_gram738_left_eq box12112_23_gram738_right_eq box12112_23_gram739_checked box12112_23_gram740_checked

def box12112_23_gram736 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b26393629271653261326032 2 8 (-128517674419538) box12112_23_gram737 box12112_23_gram738
private theorem box12112_23_gram736_checked : box12112_23_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram730_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram736_run box12112_23_gram736_left_eq box12112_23_gram736_right_eq box12112_23_gram737_checked box12112_23_gram738_checked

def box12112_23_gram730 : Tree 12 := .split 12 0x7285752172857521728371834253b1628152813251322130 3 6 (54350821577073) box12112_23_gram731 box12112_23_gram736
private theorem box12112_23_gram730_checked : box12112_23_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram718_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram730_run box12112_23_gram730_left_eq box12112_23_gram730_right_eq box12112_23_gram731_checked box12112_23_gram736_checked

def box12112_23_gram718 : Tree 12 := .split 2 0x91727285 2 3 (64852635595347) box12112_23_gram719 box12112_23_gram730
private theorem box12112_23_gram718_checked : box12112_23_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram710_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram718_run box12112_23_gram718_left_eq box12112_23_gram718_right_eq box12112_23_gram719_checked box12112_23_gram730_checked

def box12112_23_gram710 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-139903880076991) box12112_23_gram711 box12112_23_gram718
theorem box12112_23_gram710_checked : box12112_23_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram680_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram710_run box12112_23_gram710_left_eq box12112_23_gram710_right_eq box12112_23_gram711_checked box12112_23_gram718_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

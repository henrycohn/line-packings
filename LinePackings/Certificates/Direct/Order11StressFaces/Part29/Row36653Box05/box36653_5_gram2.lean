module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_5_gram2_run : box36653_5_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram1_left

private def box36653_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram1_left 0 0 5 8 (-94653691289030) false).map Grid.toRows)
private def box36653_5_gram2_left : Option (Grid 11) := box36653_5_gram2_leftRows.map Grid.ofRows
private theorem box36653_5_gram2_left_eq : splitChild? row36653Orientation.signs box36653_5_gram1_left 0 0 5 8 (-94653691289030) false = box36653_5_gram2_left := by decide +kernel

private def box36653_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram1_left 0 0 5 8 (-94653691289030) true).map Grid.toRows)
private def box36653_5_gram2_right : Option (Grid 11) := box36653_5_gram2_rightRows.map Grid.ofRows
private theorem box36653_5_gram2_right_eq : splitChild? row36653Orientation.signs box36653_5_gram1_left 0 0 5 8 (-94653691289030) true = box36653_5_gram2_right := by decide +kernel

private theorem box36653_5_gram3_run : box36653_5_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram2_left

private def box36653_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram2_left 0 0 0 5 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram3_left : Option (Grid 11) := box36653_5_gram3_leftRows.map Grid.ofRows
private theorem box36653_5_gram3_left_eq : splitChild? row36653Orientation.signs box36653_5_gram2_left 0 0 0 5 (43582074770383) false = box36653_5_gram3_left := by decide +kernel

private def box36653_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram2_left 0 0 0 5 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram3_right : Option (Grid 11) := box36653_5_gram3_rightRows.map Grid.ofRows
private theorem box36653_5_gram3_right_eq : splitChild? row36653Orientation.signs box36653_5_gram2_left 0 0 0 5 (43582074770383) true = box36653_5_gram3_right := by decide +kernel

private def box36653_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150))).map Grid.toRows)
private def box36653_5_gram4_run0 : Option (Grid 11) := box36653_5_gram4_run0Rows.map Grid.ofRows
private theorem box36653_5_gram4_run0_eq : (box36653_5_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150)) = box36653_5_gram4_run0 := by decide +kernel

private theorem box36653_5_gram4_run : box36653_5_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150) = box36653_5_gram4_run0 :=
  box36653_5_gram4_run0_eq

private def box36653_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram4_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram4_left : Option (Grid 11) := box36653_5_gram4_leftRows.map Grid.ofRows
private theorem box36653_5_gram4_left_eq : splitChild? row36653Orientation.signs box36653_5_gram4_run0 0 0 0 8 (43582074770383) false = box36653_5_gram4_left := by decide +kernel

private def box36653_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram4_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram4_right : Option (Grid 11) := box36653_5_gram4_rightRows.map Grid.ofRows
private theorem box36653_5_gram4_right_eq : splitChild? row36653Orientation.signs box36653_5_gram4_run0 0 0 0 8 (43582074770383) true = box36653_5_gram4_right := by decide +kernel

private def box36653_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram4_left.bind (run row36653Orientation.signs 3 0x805185a0a083))).map Grid.toRows)
private def box36653_5_gram5_run0 : Option (Grid 11) := box36653_5_gram5_run0Rows.map Grid.ofRows
private theorem box36653_5_gram5_run0_eq : (box36653_5_gram4_left.bind (run row36653Orientation.signs 3 0x805185a0a083)) = box36653_5_gram5_run0 := by decide +kernel

private theorem box36653_5_gram5_run : box36653_5_gram4_left.bind (run row36653Orientation.signs 3 0x805185a0a083) = box36653_5_gram5_run0 :=
  box36653_5_gram5_run0_eq

def box36653_5_gram5 : Tree 11 := .close 3 0x805185a0a083
private theorem box36653_5_gram5_checked : box36653_5_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram5_run (by decide +kernel)

private def box36653_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram4_right.bind (run row36653Orientation.signs 2 0x82108150))).map Grid.toRows)
private def box36653_5_gram6_run0 : Option (Grid 11) := box36653_5_gram6_run0Rows.map Grid.ofRows
private theorem box36653_5_gram6_run0_eq : (box36653_5_gram4_right.bind (run row36653Orientation.signs 2 0x82108150)) = box36653_5_gram6_run0 := by decide +kernel

private theorem box36653_5_gram6_run : box36653_5_gram4_right.bind (run row36653Orientation.signs 2 0x82108150) = box36653_5_gram6_run0 :=
  box36653_5_gram6_run0_eq

private def box36653_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram6_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram6_left : Option (Grid 11) := box36653_5_gram6_leftRows.map Grid.ofRows
private theorem box36653_5_gram6_left_eq : splitChild? row36653Orientation.signs box36653_5_gram6_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram6_left := by decide +kernel

private def box36653_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram6_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram6_right : Option (Grid 11) := box36653_5_gram6_rightRows.map Grid.ofRows
private theorem box36653_5_gram6_right_eq : splitChild? row36653Orientation.signs box36653_5_gram6_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram6_right := by decide +kernel

private def box36653_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_5_gram7_run0 : Option (Grid 11) := box36653_5_gram7_run0Rows.map Grid.ofRows
private theorem box36653_5_gram7_run0_eq : (box36653_5_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_5_gram7_run0 := by decide +kernel

private theorem box36653_5_gram7_run : box36653_5_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_5_gram7_run0 :=
  box36653_5_gram7_run0_eq

def box36653_5_gram7 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_5_gram7_checked : box36653_5_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram7_run (by decide +kernel)

private def box36653_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285))).map Grid.toRows)
private def box36653_5_gram8_run0 : Option (Grid 11) := box36653_5_gram8_run0Rows.map Grid.ofRows
private theorem box36653_5_gram8_run0_eq : (box36653_5_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285)) = box36653_5_gram8_run0 := by decide +kernel

private theorem box36653_5_gram8_run : box36653_5_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a083a052a285) = box36653_5_gram8_run0 :=
  box36653_5_gram8_run0_eq

def box36653_5_gram8 : Tree 11 := .close 4 0x80a5a083a052a285
private theorem box36653_5_gram8_checked : box36653_5_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram8_run (by decide +kernel)

def box36653_5_gram6 : Tree 11 := .split 2 0x82108150 5 8 (-145725307807677) box36653_5_gram7 box36653_5_gram8
private theorem box36653_5_gram6_checked : box36653_5_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram6_run box36653_5_gram6_left_eq box36653_5_gram6_right_eq box36653_5_gram7_checked box36653_5_gram8_checked

def box36653_5_gram4 : Tree 11 := .split 3 0xa05150212150 0 8 (43582074770383) box36653_5_gram5 box36653_5_gram6
private theorem box36653_5_gram4_checked : box36653_5_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram4_run box36653_5_gram4_left_eq box36653_5_gram4_right_eq box36653_5_gram5_checked box36653_5_gram6_checked

private def box36653_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram3_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram9_run0 : Option (Grid 11) := box36653_5_gram9_run0Rows.map Grid.ofRows
private theorem box36653_5_gram9_run0_eq : (box36653_5_gram3_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram9_run0 := by decide +kernel

private theorem box36653_5_gram9_run : box36653_5_gram3_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram9_run0 :=
  box36653_5_gram9_run0_eq

private def box36653_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram9_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram9_left : Option (Grid 11) := box36653_5_gram9_leftRows.map Grid.ofRows
private theorem box36653_5_gram9_left_eq : splitChild? row36653Orientation.signs box36653_5_gram9_run0 0 0 0 8 (43582074770383) false = box36653_5_gram9_left := by decide +kernel

private def box36653_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram9_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram9_right : Option (Grid 11) := box36653_5_gram9_rightRows.map Grid.ofRows
private theorem box36653_5_gram9_right_eq : splitChild? row36653Orientation.signs box36653_5_gram9_run0 0 0 0 8 (43582074770383) true = box36653_5_gram9_right := by decide +kernel

private def box36653_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180))).map Grid.toRows)
private def box36653_5_gram10_run0 : Option (Grid 11) := box36653_5_gram10_run0Rows.map Grid.ofRows
private theorem box36653_5_gram10_run0_eq : (box36653_5_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180)) = box36653_5_gram10_run0 := by decide +kernel

private theorem box36653_5_gram10_run : box36653_5_gram9_left.bind (run row36653Orientation.signs 5 0x603282303210a0833180) = box36653_5_gram10_run0 :=
  box36653_5_gram10_run0_eq

private def box36653_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram10_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram10_left : Option (Grid 11) := box36653_5_gram10_leftRows.map Grid.ofRows
private theorem box36653_5_gram10_left_eq : splitChild? row36653Orientation.signs box36653_5_gram10_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram10_left := by decide +kernel

private def box36653_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram10_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram10_right : Option (Grid 11) := box36653_5_gram10_rightRows.map Grid.ofRows
private theorem box36653_5_gram10_right_eq : splitChild? row36653Orientation.signs box36653_5_gram10_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram10_right := by decide +kernel

private def box36653_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram10_left.bind (run row36653Orientation.signs 6 0x80a5a08585a050a8a052a285))).map Grid.toRows)
private def box36653_5_gram11_run0 : Option (Grid 11) := box36653_5_gram11_run0Rows.map Grid.ofRows
private theorem box36653_5_gram11_run0_eq : (box36653_5_gram10_left.bind (run row36653Orientation.signs 6 0x80a5a08585a050a8a052a285)) = box36653_5_gram11_run0 := by decide +kernel

private theorem box36653_5_gram11_run : box36653_5_gram10_left.bind (run row36653Orientation.signs 6 0x80a5a08585a050a8a052a285) = box36653_5_gram11_run0 :=
  box36653_5_gram11_run0_eq

def box36653_5_gram11 : Tree 11 := .close 6 0x80a5a08585a050a8a052a285
private theorem box36653_5_gram11_checked : box36653_5_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram11_run (by decide +kernel)

private def box36653_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285))).map Grid.toRows)
private def box36653_5_gram12_run0 : Option (Grid 11) := box36653_5_gram12_run0Rows.map Grid.ofRows
private theorem box36653_5_gram12_run0_eq : (box36653_5_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285)) = box36653_5_gram12_run0 := by decide +kernel

private theorem box36653_5_gram12_run : box36653_5_gram10_right.bind (run row36653Orientation.signs 3 0xa05253a8a285) = box36653_5_gram12_run0 :=
  box36653_5_gram12_run0_eq

private def box36653_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram12_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram12_left : Option (Grid 11) := box36653_5_gram12_leftRows.map Grid.ofRows
private theorem box36653_5_gram12_left_eq : splitChild? row36653Orientation.signs box36653_5_gram12_run0 0 0 0 5 (69117883029706) false = box36653_5_gram12_left := by decide +kernel

private def box36653_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram12_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram12_right : Option (Grid 11) := box36653_5_gram12_rightRows.map Grid.ofRows
private theorem box36653_5_gram12_right_eq : splitChild? row36653Orientation.signs box36653_5_gram12_run0 0 0 0 5 (69117883029706) true = box36653_5_gram12_right := by decide +kernel

private def box36653_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram12_left.bind (run row36653Orientation.signs 6 0x508680a5a085658285a08250))).map Grid.toRows)
private def box36653_5_gram13_run0 : Option (Grid 11) := box36653_5_gram13_run0Rows.map Grid.ofRows
private theorem box36653_5_gram13_run0_eq : (box36653_5_gram12_left.bind (run row36653Orientation.signs 6 0x508680a5a085658285a08250)) = box36653_5_gram13_run0 := by decide +kernel

private theorem box36653_5_gram13_run : box36653_5_gram12_left.bind (run row36653Orientation.signs 6 0x508680a5a085658285a08250) = box36653_5_gram13_run0 :=
  box36653_5_gram13_run0_eq

def box36653_5_gram13 : Tree 11 := .close 6 0x508680a5a085658285a08250
private theorem box36653_5_gram13_checked : box36653_5_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram13_run (by decide +kernel)

private def box36653_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram12_right.bind (run row36653Orientation.signs 8 0x31808150315053a8a36585a06580a38053203120321080a5a685a0856085658282502150))).map Grid.toRows)
private def box36653_5_gram14_run0 : Option (Grid 11) := box36653_5_gram14_run0Rows.map Grid.ofRows
private theorem box36653_5_gram14_run0_eq : (box36653_5_gram12_right.bind (run row36653Orientation.signs 8 0x31808150315053a8a36585a06580a38053203120321080a5a685a0856085658282502150)) = box36653_5_gram14_run0 := by decide +kernel

private def box36653_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram14_run0.bind (run row36653Orientation.signs 8 0x31808150315053a8a36585a06580a38053203120))).map Grid.toRows)
private def box36653_5_gram14_run8 : Option (Grid 11) := box36653_5_gram14_run8Rows.map Grid.ofRows
private theorem box36653_5_gram14_run8_eq : (box36653_5_gram14_run0.bind (run row36653Orientation.signs 8 0x31808150315053a8a36585a06580a38053203120)) = box36653_5_gram14_run8 := by decide +kernel

private def box36653_5_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram14_run8.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_5_gram14_run16 : Option (Grid 11) := box36653_5_gram14_run16Rows.map Grid.ofRows
private theorem box36653_5_gram14_run16_eq : (box36653_5_gram14_run8.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_5_gram14_run16 := by decide +kernel

private theorem box36653_5_gram14_run : box36653_5_gram12_right.bind (run row36653Orientation.signs 18 0x31808150315053a8a36585a06580a38053203120321080a5a685a0856085658282502150) = box36653_5_gram14_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x31808150315053a8a36585a06580a38053203120321080a5a685a0856085658282502150 box36653_5_gram14_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x31808150315053a8a36585a06580a38053203120 box36653_5_gram14_run8_eq (box36653_5_gram14_run16_eq))

def box36653_5_gram14 : Tree 11 := .close 18 0x31808150315053a8a36585a06580a38053203120321080a5a685a0856085658282502150
private theorem box36653_5_gram14_checked : box36653_5_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram14_run (by decide +kernel)

def box36653_5_gram12 : Tree 11 := .split 3 0xa05253a8a285 0 5 (69117883029706) box36653_5_gram13 box36653_5_gram14
private theorem box36653_5_gram12_checked : box36653_5_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram12_run box36653_5_gram12_left_eq box36653_5_gram12_right_eq box36653_5_gram13_checked box36653_5_gram14_checked

def box36653_5_gram10 : Tree 11 := .split 5 0x603282303210a0833180 5 8 (-145725307807677) box36653_5_gram11 box36653_5_gram12
private theorem box36653_5_gram10_checked : box36653_5_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram10_run box36653_5_gram10_left_eq box36653_5_gram10_right_eq box36653_5_gram11_checked box36653_5_gram12_checked

private def box36653_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram15_run0 : Option (Grid 11) := box36653_5_gram15_run0Rows.map Grid.ofRows
private theorem box36653_5_gram15_run0_eq : (box36653_5_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram15_run0 := by decide +kernel

private theorem box36653_5_gram15_run : box36653_5_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram15_run0 :=
  box36653_5_gram15_run0_eq

private def box36653_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram15_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram15_left : Option (Grid 11) := box36653_5_gram15_leftRows.map Grid.ofRows
private theorem box36653_5_gram15_left_eq : splitChild? row36653Orientation.signs box36653_5_gram15_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram15_left := by decide +kernel

private def box36653_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram15_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram15_right : Option (Grid 11) := box36653_5_gram15_rightRows.map Grid.ofRows
private theorem box36653_5_gram15_right_eq : splitChild? row36653Orientation.signs box36653_5_gram15_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram15_right := by decide +kernel

private def box36653_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram15_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_5_gram16_run0 : Option (Grid 11) := box36653_5_gram16_run0Rows.map Grid.ofRows
private theorem box36653_5_gram16_run0_eq : (box36653_5_gram15_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_5_gram16_run0 := by decide +kernel

private theorem box36653_5_gram16_run : box36653_5_gram15_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_5_gram16_run0 :=
  box36653_5_gram16_run0_eq

private def box36653_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram16_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram16_left : Option (Grid 11) := box36653_5_gram16_leftRows.map Grid.ofRows
private theorem box36653_5_gram16_left_eq : splitChild? row36653Orientation.signs box36653_5_gram16_run0 0 0 0 5 (69117883029706) false = box36653_5_gram16_left := by decide +kernel

private def box36653_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram16_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram16_right : Option (Grid 11) := box36653_5_gram16_rightRows.map Grid.ofRows
private theorem box36653_5_gram16_right_eq : splitChild? row36653Orientation.signs box36653_5_gram16_run0 0 0 0 5 (69117883029706) true = box36653_5_gram16_right := by decide +kernel

private def box36653_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052))).map Grid.toRows)
private def box36653_5_gram17_run0 : Option (Grid 11) := box36653_5_gram17_run0Rows.map Grid.ofRows
private theorem box36653_5_gram17_run0_eq : (box36653_5_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052)) = box36653_5_gram17_run0 := by decide +kernel

private theorem box36653_5_gram17_run : box36653_5_gram16_left.bind (run row36653Orientation.signs 3 0x80a5a054a052) = box36653_5_gram17_run0 :=
  box36653_5_gram17_run0_eq

def box36653_5_gram17 : Tree 11 := .close 3 0x80a5a054a052
private theorem box36653_5_gram17_checked : box36653_5_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram17_run (by decide +kernel)

private def box36653_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram16_right.bind (run row36653Orientation.signs 8 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a080a5a085a054a052a285821060522150))).map Grid.toRows)
private def box36653_5_gram18_run0 : Option (Grid 11) := box36653_5_gram18_run0Rows.map Grid.ofRows
private theorem box36653_5_gram18_run0_eq : (box36653_5_gram16_right.bind (run row36653Orientation.signs 8 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a080a5a085a054a052a285821060522150)) = box36653_5_gram18_run0 := by decide +kernel

private def box36653_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram18_run0.bind (run row36653Orientation.signs 8 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a0))).map Grid.toRows)
private def box36653_5_gram18_run8 : Option (Grid 11) := box36653_5_gram18_run8Rows.map Grid.ofRows
private theorem box36653_5_gram18_run8_eq : (box36653_5_gram18_run0.bind (run row36653Orientation.signs 8 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a0)) = box36653_5_gram18_run8 := by decide +kernel

private def box36653_5_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram18_run8.bind (run row36653Orientation.signs 7 0xa0636052a680653053a8a386a085))).map Grid.toRows)
private def box36653_5_gram18_run16 : Option (Grid 11) := box36653_5_gram18_run16Rows.map Grid.ofRows
private theorem box36653_5_gram18_run16_eq : (box36653_5_gram18_run8.bind (run row36653Orientation.signs 7 0xa0636052a680653053a8a386a085)) = box36653_5_gram18_run16 := by decide +kernel

private theorem box36653_5_gram18_run : box36653_5_gram16_right.bind (run row36653Orientation.signs 23 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a080a5a085a054a052a285821060522150) = box36653_5_gram18_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a080a5a085a054a052a285821060522150 box36653_5_gram18_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a0 box36653_5_gram18_run8_eq (box36653_5_gram18_run16_eq))

def box36653_5_gram18 : Tree 11 := .close 23 0xa0636052a680653053a8a386a085605285a065a0a680a685a085a08385a080a5a085a054a052a285821060522150
private theorem box36653_5_gram18_checked : box36653_5_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram18_run (by decide +kernel)

def box36653_5_gram16 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (69117883029706) box36653_5_gram17 box36653_5_gram18
private theorem box36653_5_gram16_checked : box36653_5_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram16_run box36653_5_gram16_left_eq box36653_5_gram16_right_eq box36653_5_gram17_checked box36653_5_gram18_checked

private def box36653_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram15_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_5_gram19_run0 : Option (Grid 11) := box36653_5_gram19_run0Rows.map Grid.ofRows
private theorem box36653_5_gram19_run0_eq : (box36653_5_gram15_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_5_gram19_run0 := by decide +kernel

private theorem box36653_5_gram19_run : box36653_5_gram15_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_5_gram19_run0 :=
  box36653_5_gram19_run0_eq

private def box36653_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram19_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram19_left : Option (Grid 11) := box36653_5_gram19_leftRows.map Grid.ofRows
private theorem box36653_5_gram19_left_eq : splitChild? row36653Orientation.signs box36653_5_gram19_run0 0 0 0 5 (69117883029706) false = box36653_5_gram19_left := by decide +kernel

private def box36653_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram19_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram19_right : Option (Grid 11) := box36653_5_gram19_rightRows.map Grid.ofRows
private theorem box36653_5_gram19_right_eq : splitChild? row36653Orientation.signs box36653_5_gram19_run0 0 0 0 5 (69117883029706) true = box36653_5_gram19_right := by decide +kernel

private def box36653_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram19_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083825080a5a052))).map Grid.toRows)
private def box36653_5_gram20_run0 : Option (Grid 11) := box36653_5_gram20_run0Rows.map Grid.ofRows
private theorem box36653_5_gram20_run0_eq : (box36653_5_gram19_left.bind (run row36653Orientation.signs 8 0xa08585a0a083a05280a5a285a083825080a5a052)) = box36653_5_gram20_run0 := by decide +kernel

private def box36653_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram20_run0.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_5_gram20_run8 : Option (Grid 11) := box36653_5_gram20_run8Rows.map Grid.ofRows
private theorem box36653_5_gram20_run8_eq : (box36653_5_gram20_run0.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_5_gram20_run8 := by decide +kernel

private theorem box36653_5_gram20_run : box36653_5_gram19_left.bind (run row36653Orientation.signs 10 0xa08585a0a083a05280a5a285a083825080a5a052) = box36653_5_gram20_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa08585a0a083a05280a5a285a083825080a5a052 box36653_5_gram20_run0_eq (box36653_5_gram20_run8_eq)

def box36653_5_gram20 : Tree 11 := .close 10 0xa08585a0a083a05280a5a285a083825080a5a052
private theorem box36653_5_gram20_checked : box36653_5_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram20_run (by decide +kernel)

private def box36653_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram19_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150))).map Grid.toRows)
private def box36653_5_gram21_run0 : Option (Grid 11) := box36653_5_gram21_run0Rows.map Grid.ofRows
private theorem box36653_5_gram21_run0_eq : (box36653_5_gram19_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150)) = box36653_5_gram21_run0 := by decide +kernel

private theorem box36653_5_gram21_run : box36653_5_gram19_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150) = box36653_5_gram21_run0 :=
  box36653_5_gram21_run0_eq

private def box36653_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram21_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram21_left : Option (Grid 11) := box36653_5_gram21_leftRows.map Grid.ofRows
private theorem box36653_5_gram21_left_eq : splitChild? row36653Orientation.signs box36653_5_gram21_run0 0 0 0 8 (69117883029706) false = box36653_5_gram21_left := by decide +kernel

private def box36653_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram21_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram21_right : Option (Grid 11) := box36653_5_gram21_rightRows.map Grid.ofRows
private theorem box36653_5_gram21_right_eq : splitChild? row36653Orientation.signs box36653_5_gram21_run0 0 0 0 8 (69117883029706) true = box36653_5_gram21_right := by decide +kernel

private def box36653_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram21_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_5_gram22_run0 : Option (Grid 11) := box36653_5_gram22_run0Rows.map Grid.ofRows
private theorem box36653_5_gram22_run0_eq : (box36653_5_gram21_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_5_gram22_run0 := by decide +kernel

private theorem box36653_5_gram22_run : box36653_5_gram21_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_5_gram22_run0 :=
  box36653_5_gram22_run0_eq

def box36653_5_gram22 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_5_gram22_checked : box36653_5_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram22_run (by decide +kernel)

private def box36653_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram21_right.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_5_gram23_run0 : Option (Grid 11) := box36653_5_gram23_run0Rows.map Grid.ofRows
private theorem box36653_5_gram23_run0_eq : (box36653_5_gram21_right.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_5_gram23_run0 := by decide +kernel

private theorem box36653_5_gram23_run : box36653_5_gram21_right.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_5_gram23_run0 :=
  box36653_5_gram23_run0_eq

private def box36653_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram23_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram23_left : Option (Grid 11) := box36653_5_gram23_leftRows.map Grid.ofRows
private theorem box36653_5_gram23_left_eq : splitChild? row36653Orientation.signs box36653_5_gram23_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram23_left := by decide +kernel

private def box36653_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram23_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram23_right : Option (Grid 11) := box36653_5_gram23_rightRows.map Grid.ofRows
private theorem box36653_5_gram23_right_eq : splitChild? row36653Orientation.signs box36653_5_gram23_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram23_right := by decide +kernel

private def box36653_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram23_left.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_5_gram24_run0 : Option (Grid 11) := box36653_5_gram24_run0Rows.map Grid.ofRows
private theorem box36653_5_gram24_run0_eq : (box36653_5_gram23_left.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_5_gram24_run0 := by decide +kernel

private theorem box36653_5_gram24_run : box36653_5_gram23_left.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_5_gram24_run0 :=
  box36653_5_gram24_run0_eq

def box36653_5_gram24 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_5_gram24_checked : box36653_5_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram24_run (by decide +kernel)

private def box36653_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram23_right.bind (run row36653Orientation.signs 6 0x30a5a385a085508385a05380))).map Grid.toRows)
private def box36653_5_gram25_run0 : Option (Grid 11) := box36653_5_gram25_run0Rows.map Grid.ofRows
private theorem box36653_5_gram25_run0_eq : (box36653_5_gram23_right.bind (run row36653Orientation.signs 6 0x30a5a385a085508385a05380)) = box36653_5_gram25_run0 := by decide +kernel

private theorem box36653_5_gram25_run : box36653_5_gram23_right.bind (run row36653Orientation.signs 6 0x30a5a385a085508385a05380) = box36653_5_gram25_run0 :=
  box36653_5_gram25_run0_eq

def box36653_5_gram25 : Tree 11 := .close 6 0x30a5a385a085508385a05380
private theorem box36653_5_gram25_checked : box36653_5_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram25_run (by decide +kernel)

def box36653_5_gram23 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-120189499548354) box36653_5_gram24 box36653_5_gram25
private theorem box36653_5_gram23_checked : box36653_5_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram23_run box36653_5_gram23_left_eq box36653_5_gram23_right_eq box36653_5_gram24_checked box36653_5_gram25_checked

def box36653_5_gram21 : Tree 11 := .split 5 0xa052a285821081502150 0 8 (69117883029706) box36653_5_gram22 box36653_5_gram23
private theorem box36653_5_gram21_checked : box36653_5_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram21_run box36653_5_gram21_left_eq box36653_5_gram21_right_eq box36653_5_gram22_checked box36653_5_gram23_checked

def box36653_5_gram19 : Tree 11 := .split 2 0x53a8a285 0 5 (69117883029706) box36653_5_gram20 box36653_5_gram21
private theorem box36653_5_gram19_checked : box36653_5_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram19_run box36653_5_gram19_left_eq box36653_5_gram19_right_eq box36653_5_gram20_checked box36653_5_gram21_checked

def box36653_5_gram15 : Tree 11 := .split 1 0xa083 5 8 (-145725307807677) box36653_5_gram16 box36653_5_gram19
private theorem box36653_5_gram15_checked : box36653_5_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram15_run box36653_5_gram15_left_eq box36653_5_gram15_right_eq box36653_5_gram16_checked box36653_5_gram19_checked

def box36653_5_gram9 : Tree 11 := .split 1 0x2150 0 8 (43582074770383) box36653_5_gram10 box36653_5_gram15
private theorem box36653_5_gram9_checked : box36653_5_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram9_run box36653_5_gram9_left_eq box36653_5_gram9_right_eq box36653_5_gram10_checked box36653_5_gram15_checked

def box36653_5_gram3 : Tree 11 := .split 0 0x0 0 5 (43582074770383) box36653_5_gram4 box36653_5_gram9
private theorem box36653_5_gram3_checked : box36653_5_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram3_run box36653_5_gram3_left_eq box36653_5_gram3_right_eq box36653_5_gram4_checked box36653_5_gram9_checked

private def box36653_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram2_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram26_run0 : Option (Grid 11) := box36653_5_gram26_run0Rows.map Grid.ofRows
private theorem box36653_5_gram26_run0_eq : (box36653_5_gram2_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram26_run0 := by decide +kernel

private theorem box36653_5_gram26_run : box36653_5_gram2_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram26_run0 :=
  box36653_5_gram26_run0_eq

private def box36653_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram26_run0 0 0 0 5 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram26_left : Option (Grid 11) := box36653_5_gram26_leftRows.map Grid.ofRows
private theorem box36653_5_gram26_left_eq : splitChild? row36653Orientation.signs box36653_5_gram26_run0 0 0 0 5 (43582074770383) false = box36653_5_gram26_left := by decide +kernel

private def box36653_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram26_run0 0 0 0 5 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram26_right : Option (Grid 11) := box36653_5_gram26_rightRows.map Grid.ofRows
private theorem box36653_5_gram26_right_eq : splitChild? row36653Orientation.signs box36653_5_gram26_run0 0 0 0 5 (43582074770383) true = box36653_5_gram26_right := by decide +kernel

private def box36653_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram26_left.bind (run row36653Orientation.signs 8 0x502121505320321050212150312050212150))).map Grid.toRows)
private def box36653_5_gram27_run0 : Option (Grid 11) := box36653_5_gram27_run0Rows.map Grid.ofRows
private theorem box36653_5_gram27_run0_eq : (box36653_5_gram26_left.bind (run row36653Orientation.signs 8 0x502121505320321050212150312050212150)) = box36653_5_gram27_run0 := by decide +kernel

private def box36653_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram27_run0.bind (run row36653Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36653_5_gram27_run8 : Option (Grid 11) := box36653_5_gram27_run8Rows.map Grid.ofRows
private theorem box36653_5_gram27_run8_eq : (box36653_5_gram27_run0.bind (run row36653Orientation.signs 1 0x5021)) = box36653_5_gram27_run8 := by decide +kernel

private theorem box36653_5_gram27_run : box36653_5_gram26_left.bind (run row36653Orientation.signs 9 0x502121505320321050212150312050212150) = box36653_5_gram27_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x502121505320321050212150312050212150 box36653_5_gram27_run0_eq (box36653_5_gram27_run8_eq)

private def box36653_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram27_run8 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram27_left : Option (Grid 11) := box36653_5_gram27_leftRows.map Grid.ofRows
private theorem box36653_5_gram27_left_eq : splitChild? row36653Orientation.signs box36653_5_gram27_run8 0 0 0 8 (43582074770383) false = box36653_5_gram27_left := by decide +kernel

private def box36653_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram27_run8 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram27_right : Option (Grid 11) := box36653_5_gram27_rightRows.map Grid.ofRows
private theorem box36653_5_gram27_right_eq : splitChild? row36653Orientation.signs box36653_5_gram27_run8 0 0 0 8 (43582074770383) true = box36653_5_gram27_right := by decide +kernel

private def box36653_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram27_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a34243814251548082308130321031203210408131808150))).map Grid.toRows)
private def box36653_5_gram28_run0 : Option (Grid 11) := box36653_5_gram28_run0Rows.map Grid.ofRows
private theorem box36653_5_gram28_run0_eq : (box36653_5_gram27_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a34243814251548082308130321031203210408131808150)) = box36653_5_gram28_run0 := by decide +kernel

private def box36653_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram28_run0.bind (run row36653Orientation.signs 7 0x21a5a285a183a342438142515480))).map Grid.toRows)
private def box36653_5_gram28_run8 : Option (Grid 11) := box36653_5_gram28_run8Rows.map Grid.ofRows
private theorem box36653_5_gram28_run8_eq : (box36653_5_gram28_run0.bind (run row36653Orientation.signs 7 0x21a5a285a183a342438142515480)) = box36653_5_gram28_run8 := by decide +kernel

private theorem box36653_5_gram28_run : box36653_5_gram27_left.bind (run row36653Orientation.signs 15 0x21a5a285a183a34243814251548082308130321031203210408131808150) = box36653_5_gram28_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x21a5a285a183a34243814251548082308130321031203210408131808150 box36653_5_gram28_run0_eq (box36653_5_gram28_run8_eq)

def box36653_5_gram28 : Tree 11 := .close 15 0x21a5a285a183a34243814251548082308130321031203210408131808150
private theorem box36653_5_gram28_checked : box36653_5_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram28_run (by decide +kernel)

private theorem box36653_5_gram29_run : box36653_5_gram27_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram27_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram27_right

private def box36653_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram27_right 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram29_left : Option (Grid 11) := box36653_5_gram29_leftRows.map Grid.ofRows
private theorem box36653_5_gram29_left_eq : splitChild? row36653Orientation.signs box36653_5_gram27_right 0 0 5 8 (-43582074770383) false = box36653_5_gram29_left := by decide +kernel

private def box36653_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram27_right 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram29_right : Option (Grid 11) := box36653_5_gram29_rightRows.map Grid.ofRows
private theorem box36653_5_gram29_right_eq : splitChild? row36653Orientation.signs box36653_5_gram27_right 0 0 5 8 (-43582074770383) true = box36653_5_gram29_right := by decide +kernel

private def box36653_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram29_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_5_gram30_run0 : Option (Grid 11) := box36653_5_gram30_run0Rows.map Grid.ofRows
private theorem box36653_5_gram30_run0_eq : (box36653_5_gram29_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_5_gram30_run0 := by decide +kernel

private theorem box36653_5_gram30_run : box36653_5_gram29_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_5_gram30_run0 :=
  box36653_5_gram30_run0_eq

def box36653_5_gram30 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_5_gram30_checked : box36653_5_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram30_run (by decide +kernel)

private def box36653_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram29_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210408131808150))).map Grid.toRows)
private def box36653_5_gram31_run0 : Option (Grid 11) := box36653_5_gram31_run0Rows.map Grid.ofRows
private theorem box36653_5_gram31_run0_eq : (box36653_5_gram29_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210408131808150)) = box36653_5_gram31_run0 := by decide +kernel

private def box36653_5_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram31_run0.bind (run row36653Orientation.signs 4 0xa054a083a342a042))).map Grid.toRows)
private def box36653_5_gram31_run8 : Option (Grid 11) := box36653_5_gram31_run8Rows.map Grid.ofRows
private theorem box36653_5_gram31_run8_eq : (box36653_5_gram31_run0.bind (run row36653Orientation.signs 4 0xa054a083a342a042)) = box36653_5_gram31_run8 := by decide +kernel

private theorem box36653_5_gram31_run : box36653_5_gram29_right.bind (run row36653Orientation.signs 12 0xa054a083a342a0424251a051405154803210408131808150) = box36653_5_gram31_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a342a0424251a051405154803210408131808150 box36653_5_gram31_run0_eq (box36653_5_gram31_run8_eq)

def box36653_5_gram31 : Tree 11 := .close 12 0xa054a083a342a0424251a051405154803210408131808150
private theorem box36653_5_gram31_checked : box36653_5_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram31_run (by decide +kernel)

def box36653_5_gram29 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram30 box36653_5_gram31
private theorem box36653_5_gram29_checked : box36653_5_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram29_run box36653_5_gram29_left_eq box36653_5_gram29_right_eq box36653_5_gram30_checked box36653_5_gram31_checked

def box36653_5_gram27 : Tree 11 := .split 9 0x502121505320321050212150312050212150 0 8 (43582074770383) box36653_5_gram28 box36653_5_gram29
private theorem box36653_5_gram27_checked : box36653_5_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram27_run box36653_5_gram27_left_eq box36653_5_gram27_right_eq box36653_5_gram28_checked box36653_5_gram29_checked

private def box36653_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram26_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_5_gram32_run0 : Option (Grid 11) := box36653_5_gram32_run0Rows.map Grid.ofRows
private theorem box36653_5_gram32_run0_eq : (box36653_5_gram26_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_5_gram32_run0 := by decide +kernel

private theorem box36653_5_gram32_run : box36653_5_gram26_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_5_gram32_run0 :=
  box36653_5_gram32_run0_eq

private def box36653_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram32_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram32_left : Option (Grid 11) := box36653_5_gram32_leftRows.map Grid.ofRows
private theorem box36653_5_gram32_left_eq : splitChild? row36653Orientation.signs box36653_5_gram32_run0 0 0 0 8 (43582074770383) false = box36653_5_gram32_left := by decide +kernel

private def box36653_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram32_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram32_right : Option (Grid 11) := box36653_5_gram32_rightRows.map Grid.ofRows
private theorem box36653_5_gram32_right_eq : splitChild? row36653Orientation.signs box36653_5_gram32_run0 0 0 0 8 (43582074770383) true = box36653_5_gram32_right := by decide +kernel

private def box36653_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram32_left.bind (run row36653Orientation.signs 4 0x5310321031808150))).map Grid.toRows)
private def box36653_5_gram33_run0 : Option (Grid 11) := box36653_5_gram33_run0Rows.map Grid.ofRows
private theorem box36653_5_gram33_run0_eq : (box36653_5_gram32_left.bind (run row36653Orientation.signs 4 0x5310321031808150)) = box36653_5_gram33_run0 := by decide +kernel

private theorem box36653_5_gram33_run : box36653_5_gram32_left.bind (run row36653Orientation.signs 4 0x5310321031808150) = box36653_5_gram33_run0 :=
  box36653_5_gram33_run0_eq

private def box36653_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram33_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram33_left : Option (Grid 11) := box36653_5_gram33_leftRows.map Grid.ofRows
private theorem box36653_5_gram33_left_eq : splitChild? row36653Orientation.signs box36653_5_gram33_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram33_left := by decide +kernel

private def box36653_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram33_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram33_right : Option (Grid 11) := box36653_5_gram33_rightRows.map Grid.ofRows
private theorem box36653_5_gram33_right_eq : splitChild? row36653Orientation.signs box36653_5_gram33_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram33_right := by decide +kernel

private def box36653_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram33_left.bind (run row36653Orientation.signs 8 0x532032103165653253a8a36565806120a6856085653253a8))).map Grid.toRows)
private def box36653_5_gram34_run0 : Option (Grid 11) := box36653_5_gram34_run0Rows.map Grid.ofRows
private theorem box36653_5_gram34_run0_eq : (box36653_5_gram33_left.bind (run row36653Orientation.signs 8 0x532032103165653253a8a36565806120a6856085653253a8)) = box36653_5_gram34_run0 := by decide +kernel

private def box36653_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram34_run0.bind (run row36653Orientation.signs 4 0x5320321031656532))).map Grid.toRows)
private def box36653_5_gram34_run8 : Option (Grid 11) := box36653_5_gram34_run8Rows.map Grid.ofRows
private theorem box36653_5_gram34_run8_eq : (box36653_5_gram34_run0.bind (run row36653Orientation.signs 4 0x5320321031656532)) = box36653_5_gram34_run8 := by decide +kernel

private theorem box36653_5_gram34_run : box36653_5_gram33_left.bind (run row36653Orientation.signs 12 0x532032103165653253a8a36565806120a6856085653253a8) = box36653_5_gram34_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x532032103165653253a8a36565806120a6856085653253a8 box36653_5_gram34_run0_eq (box36653_5_gram34_run8_eq)

def box36653_5_gram34 : Tree 11 := .close 12 0x532032103165653253a8a36565806120a6856085653253a8
private theorem box36653_5_gram34_checked : box36653_5_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram34_run (by decide +kernel)

private def box36653_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram33_right.bind (run row36653Orientation.signs 8 0x506454a164514051658054806120508660858065a1546532603240515480321053a8408131808150))).map Grid.toRows)
private def box36653_5_gram35_run0 : Option (Grid 11) := box36653_5_gram35_run0Rows.map Grid.ofRows
private theorem box36653_5_gram35_run0_eq : (box36653_5_gram33_right.bind (run row36653Orientation.signs 8 0x506454a164514051658054806120508660858065a1546532603240515480321053a8408131808150)) = box36653_5_gram35_run0 := by decide +kernel

private def box36653_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram35_run0.bind (run row36653Orientation.signs 8 0x506454a164514051658054806120508660858065a1546532))).map Grid.toRows)
private def box36653_5_gram35_run8 : Option (Grid 11) := box36653_5_gram35_run8Rows.map Grid.ofRows
private theorem box36653_5_gram35_run8_eq : (box36653_5_gram35_run0.bind (run row36653Orientation.signs 8 0x506454a164514051658054806120508660858065a1546532)) = box36653_5_gram35_run8 := by decide +kernel

private def box36653_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram35_run8.bind (run row36653Orientation.signs 4 0x506454a164514051))).map Grid.toRows)
private def box36653_5_gram35_run16 : Option (Grid 11) := box36653_5_gram35_run16Rows.map Grid.ofRows
private theorem box36653_5_gram35_run16_eq : (box36653_5_gram35_run8.bind (run row36653Orientation.signs 4 0x506454a164514051)) = box36653_5_gram35_run16 := by decide +kernel

private theorem box36653_5_gram35_run : box36653_5_gram33_right.bind (run row36653Orientation.signs 20 0x506454a164514051658054806120508660858065a1546532603240515480321053a8408131808150) = box36653_5_gram35_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x506454a164514051658054806120508660858065a1546532603240515480321053a8408131808150 box36653_5_gram35_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x506454a164514051658054806120508660858065a1546532 box36653_5_gram35_run8_eq (box36653_5_gram35_run16_eq))

def box36653_5_gram35 : Tree 11 := .close 20 0x506454a164514051658054806120508660858065a1546532603240515480321053a8408131808150
private theorem box36653_5_gram35_checked : box36653_5_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram35_run (by decide +kernel)

def box36653_5_gram33 : Tree 11 := .split 4 0x5310321031808150 5 8 (-43582074770383) box36653_5_gram34 box36653_5_gram35
private theorem box36653_5_gram33_checked : box36653_5_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram33_run box36653_5_gram33_left_eq box36653_5_gram33_right_eq box36653_5_gram34_checked box36653_5_gram35_checked

private theorem box36653_5_gram36_run : box36653_5_gram32_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram32_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram32_right

private def box36653_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram32_right 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram36_left : Option (Grid 11) := box36653_5_gram36_leftRows.map Grid.ofRows
private theorem box36653_5_gram36_left_eq : splitChild? row36653Orientation.signs box36653_5_gram32_right 0 0 5 8 (-43582074770383) false = box36653_5_gram36_left := by decide +kernel

private def box36653_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram32_right 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram36_right : Option (Grid 11) := box36653_5_gram36_rightRows.map Grid.ofRows
private theorem box36653_5_gram36_right_eq : splitChild? row36653Orientation.signs box36653_5_gram32_right 0 0 5 8 (-43582074770383) true = box36653_5_gram36_right := by decide +kernel

private def box36653_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram36_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram37_run0 : Option (Grid 11) := box36653_5_gram37_run0Rows.map Grid.ofRows
private theorem box36653_5_gram37_run0_eq : (box36653_5_gram36_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram37_run0 := by decide +kernel

private theorem box36653_5_gram37_run : box36653_5_gram36_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram37_run0 :=
  box36653_5_gram37_run0_eq

private def box36653_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram37_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram37_left : Option (Grid 11) := box36653_5_gram37_leftRows.map Grid.ofRows
private theorem box36653_5_gram37_left_eq : splitChild? row36653Orientation.signs box36653_5_gram37_run0 0 0 0 5 (69117883029706) false = box36653_5_gram37_left := by decide +kernel

private def box36653_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram37_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram37_right : Option (Grid 11) := box36653_5_gram37_rightRows.map Grid.ofRows
private theorem box36653_5_gram37_right_eq : splitChild? row36653Orientation.signs box36653_5_gram37_run0 0 0 0 5 (69117883029706) true = box36653_5_gram37_right := by decide +kernel

private def box36653_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram37_left.bind (run row36653Orientation.signs 8 0x53a8a38553808530805353805320321031808150))).map Grid.toRows)
private def box36653_5_gram38_run0 : Option (Grid 11) := box36653_5_gram38_run0Rows.map Grid.ofRows
private theorem box36653_5_gram38_run0_eq : (box36653_5_gram37_left.bind (run row36653Orientation.signs 8 0x53a8a38553808530805353805320321031808150)) = box36653_5_gram38_run0 := by decide +kernel

private def box36653_5_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram38_run0.bind (run row36653Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box36653_5_gram38_run8 : Option (Grid 11) := box36653_5_gram38_run8Rows.map Grid.ofRows
private theorem box36653_5_gram38_run8_eq : (box36653_5_gram38_run0.bind (run row36653Orientation.signs 2 0x53a8a385)) = box36653_5_gram38_run8 := by decide +kernel

private theorem box36653_5_gram38_run : box36653_5_gram37_left.bind (run row36653Orientation.signs 10 0x53a8a38553808530805353805320321031808150) = box36653_5_gram38_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38553808530805353805320321031808150 box36653_5_gram38_run0_eq (box36653_5_gram38_run8_eq)

def box36653_5_gram38 : Tree 11 := .close 10 0x53a8a38553808530805353805320321031808150
private theorem box36653_5_gram38_checked : box36653_5_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram38_run (by decide +kernel)

private def box36653_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram37_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150))).map Grid.toRows)
private def box36653_5_gram39_run0 : Option (Grid 11) := box36653_5_gram39_run0Rows.map Grid.ofRows
private theorem box36653_5_gram39_run0_eq : (box36653_5_gram37_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150)) = box36653_5_gram39_run0 := by decide +kernel

private theorem box36653_5_gram39_run : box36653_5_gram37_right.bind (run row36653Orientation.signs 8 0xa052538053203210a285318082508150) = box36653_5_gram39_run0 :=
  box36653_5_gram39_run0_eq

private def box36653_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram39_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram39_left : Option (Grid 11) := box36653_5_gram39_leftRows.map Grid.ofRows
private theorem box36653_5_gram39_left_eq : splitChild? row36653Orientation.signs box36653_5_gram39_run0 0 0 0 8 (69117883029706) false = box36653_5_gram39_left := by decide +kernel

private def box36653_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram39_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram39_right : Option (Grid 11) := box36653_5_gram39_rightRows.map Grid.ofRows
private theorem box36653_5_gram39_right_eq : splitChild? row36653Orientation.signs box36653_5_gram39_run0 0 0 0 8 (69117883029706) true = box36653_5_gram39_right := by decide +kernel

private def box36653_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram39_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a380a085a083))).map Grid.toRows)
private def box36653_5_gram40_run0 : Option (Grid 11) := box36653_5_gram40_run0Rows.map Grid.ofRows
private theorem box36653_5_gram40_run0_eq : (box36653_5_gram39_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a380a085a083)) = box36653_5_gram40_run0 := by decide +kernel

private theorem box36653_5_gram40_run : box36653_5_gram39_left.bind (run row36653Orientation.signs 6 0xa085a08385a0a380a085a083) = box36653_5_gram40_run0 :=
  box36653_5_gram40_run0_eq

def box36653_5_gram40 : Tree 11 := .close 6 0xa085a08385a0a380a085a083
private theorem box36653_5_gram40_checked : box36653_5_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram40_run (by decide +kernel)

private def box36653_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram39_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530))).map Grid.toRows)
private def box36653_5_gram41_run0 : Option (Grid 11) := box36653_5_gram41_run0Rows.map Grid.ofRows
private theorem box36653_5_gram41_run0_eq : (box36653_5_gram39_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530)) = box36653_5_gram41_run0 := by decide +kernel

private theorem box36653_5_gram41_run : box36653_5_gram39_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530) = box36653_5_gram41_run0 :=
  box36653_5_gram41_run0_eq

def box36653_5_gram41 : Tree 11 := .close 5 0x853053a8a38553808530
private theorem box36653_5_gram41_checked : box36653_5_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram41_run (by decide +kernel)

def box36653_5_gram39 : Tree 11 := .split 8 0xa052538053203210a285318082508150 0 8 (69117883029706) box36653_5_gram40 box36653_5_gram41
private theorem box36653_5_gram39_checked : box36653_5_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram39_run box36653_5_gram39_left_eq box36653_5_gram39_right_eq box36653_5_gram40_checked box36653_5_gram41_checked

def box36653_5_gram37 : Tree 11 := .split 1 0x53a8 0 5 (69117883029706) box36653_5_gram38 box36653_5_gram39
private theorem box36653_5_gram37_checked : box36653_5_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram37_run box36653_5_gram37_left_eq box36653_5_gram37_right_eq box36653_5_gram38_checked box36653_5_gram39_checked

private def box36653_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram36_right.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150))).map Grid.toRows)
private def box36653_5_gram42_run0 : Option (Grid 11) := box36653_5_gram42_run0Rows.map Grid.ofRows
private theorem box36653_5_gram42_run0_eq : (box36653_5_gram36_right.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150)) = box36653_5_gram42_run0 := by decide +kernel

private def box36653_5_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram42_run0.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480))).map Grid.toRows)
private def box36653_5_gram42_run8 : Option (Grid 11) := box36653_5_gram42_run8Rows.map Grid.ofRows
private theorem box36653_5_gram42_run8_eq : (box36653_5_gram42_run0.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480)) = box36653_5_gram42_run8 := by decide +kernel

private def box36653_5_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram42_run8.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1))).map Grid.toRows)
private def box36653_5_gram42_run16 : Option (Grid 11) := box36653_5_gram42_run16Rows.map Grid.ofRows
private theorem box36653_5_gram42_run16_eq : (box36653_5_gram42_run8.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1)) = box36653_5_gram42_run16 := by decide +kernel

private def box36653_5_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram42_run16.bind (run row36653Orientation.signs 4 0xa051a15050a4a054))).map Grid.toRows)
private def box36653_5_gram42_run24 : Option (Grid 11) := box36653_5_gram42_run24Rows.map Grid.ofRows
private theorem box36653_5_gram42_run24_eq : (box36653_5_gram42_run16.bind (run row36653Orientation.signs 4 0xa051a15050a4a054)) = box36653_5_gram42_run24 := by decide +kernel

private theorem box36653_5_gram42_run : box36653_5_gram36_right.bind (run row36653Orientation.signs 28 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150) = box36653_5_gram42_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150 box36653_5_gram42_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480 box36653_5_gram42_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1 box36653_5_gram42_run16_eq (box36653_5_gram42_run24_eq)))

def box36653_5_gram42 : Tree 11 := .close 28 0xa051a15050a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150
private theorem box36653_5_gram42_checked : box36653_5_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram42_run (by decide +kernel)

def box36653_5_gram36 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram37 box36653_5_gram42
private theorem box36653_5_gram36_checked : box36653_5_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram36_run box36653_5_gram36_left_eq box36653_5_gram36_right_eq box36653_5_gram37_checked box36653_5_gram42_checked

def box36653_5_gram32 : Tree 11 := .split 2 0x31202150 0 8 (43582074770383) box36653_5_gram33 box36653_5_gram36
private theorem box36653_5_gram32_checked : box36653_5_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram32_run box36653_5_gram32_left_eq box36653_5_gram32_right_eq box36653_5_gram33_checked box36653_5_gram36_checked

def box36653_5_gram26 : Tree 11 := .split 1 0x53a8 0 5 (43582074770383) box36653_5_gram27 box36653_5_gram32
private theorem box36653_5_gram26_checked : box36653_5_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram26_run box36653_5_gram26_left_eq box36653_5_gram26_right_eq box36653_5_gram27_checked box36653_5_gram32_checked

def box36653_5_gram2 : Tree 11 := .split 0 0x0 5 8 (-94653691289030) box36653_5_gram3 box36653_5_gram26
theorem box36653_5_gram2_checked : box36653_5_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram2_run box36653_5_gram2_left_eq box36653_5_gram2_right_eq box36653_5_gram3_checked box36653_5_gram26_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

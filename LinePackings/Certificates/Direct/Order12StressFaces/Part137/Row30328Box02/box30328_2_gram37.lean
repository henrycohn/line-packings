module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_2_gram37_run0 : Option (Grid 12) := box30328_2_gram37_run0Rows.map Grid.ofRows
private theorem box30328_2_gram37_run0_eq : (box30328_2_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_2_gram37_run0 := by decide +kernel

private theorem box30328_2_gram37_run : box30328_2_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_2_gram37_run0 :=
  box30328_2_gram37_run0_eq

private def box30328_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram37_run0 0 0 5 7 (-112251191496289) false).map Grid.toRows)
private def box30328_2_gram37_left : Option (Grid 12) := box30328_2_gram37_leftRows.map Grid.ofRows
private theorem box30328_2_gram37_left_eq : splitChild? row30328Orientation.signs box30328_2_gram37_run0 0 0 5 7 (-112251191496289) false = box30328_2_gram37_left := by decide +kernel

private def box30328_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram37_run0 0 0 5 7 (-112251191496289) true).map Grid.toRows)
private def box30328_2_gram37_right : Option (Grid 12) := box30328_2_gram37_rightRows.map Grid.ofRows
private theorem box30328_2_gram37_right_eq : splitChild? row30328Orientation.signs box30328_2_gram37_run0 0 0 5 7 (-112251191496289) true = box30328_2_gram37_right := by decide +kernel

private def box30328_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram37_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_2_gram38_run0 : Option (Grid 12) := box30328_2_gram38_run0Rows.map Grid.ofRows
private theorem box30328_2_gram38_run0_eq : (box30328_2_gram37_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_2_gram38_run0 := by decide +kernel

private theorem box30328_2_gram38_run : box30328_2_gram37_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_2_gram38_run0 :=
  box30328_2_gram38_run0_eq

private def box30328_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram38_run0 0 0 0 5 (62096059921958) false).map Grid.toRows)
private def box30328_2_gram38_left : Option (Grid 12) := box30328_2_gram38_leftRows.map Grid.ofRows
private theorem box30328_2_gram38_left_eq : splitChild? row30328Orientation.signs box30328_2_gram38_run0 0 0 0 5 (62096059921958) false = box30328_2_gram38_left := by decide +kernel

private def box30328_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram38_run0 0 0 0 5 (62096059921958) true).map Grid.toRows)
private def box30328_2_gram38_right : Option (Grid 12) := box30328_2_gram38_rightRows.map Grid.ofRows
private theorem box30328_2_gram38_right_eq : splitChild? row30328Orientation.signs box30328_2_gram38_run0 0 0 0 5 (62096059921958) true = box30328_2_gram38_right := by decide +kernel

private def box30328_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram38_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_2_gram39_run0 : Option (Grid 12) := box30328_2_gram39_run0Rows.map Grid.ofRows
private theorem box30328_2_gram39_run0_eq : (box30328_2_gram38_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_2_gram39_run0 := by decide +kernel

private theorem box30328_2_gram39_run : box30328_2_gram38_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_2_gram39_run0 :=
  box30328_2_gram39_run0_eq

private def box30328_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram39_run0 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram39_left : Option (Grid 12) := box30328_2_gram39_leftRows.map Grid.ofRows
private theorem box30328_2_gram39_left_eq : splitChild? row30328Orientation.signs box30328_2_gram39_run0 0 0 0 7 (156926711306594) false = box30328_2_gram39_left := by decide +kernel

private def box30328_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram39_run0 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram39_right : Option (Grid 12) := box30328_2_gram39_rightRows.map Grid.ofRows
private theorem box30328_2_gram39_right_eq : splitChild? row30328Orientation.signs box30328_2_gram39_run0 0 0 0 7 (156926711306594) true = box30328_2_gram39_right := by decide +kernel

private def box30328_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052))).map Grid.toRows)
private def box30328_2_gram40_run0 : Option (Grid 12) := box30328_2_gram40_run0Rows.map Grid.ofRows
private theorem box30328_2_gram40_run0_eq : (box30328_2_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052)) = box30328_2_gram40_run0 := by decide +kernel

private theorem box30328_2_gram40_run : box30328_2_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052) = box30328_2_gram40_run0 :=
  box30328_2_gram40_run0_eq

private def box30328_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram40_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram40_left : Option (Grid 12) := box30328_2_gram40_leftRows.map Grid.ofRows
private theorem box30328_2_gram40_left_eq : splitChild? row30328Orientation.signs box30328_2_gram40_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram40_left := by decide +kernel

private def box30328_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram40_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram40_right : Option (Grid 12) := box30328_2_gram40_rightRows.map Grid.ofRows
private theorem box30328_2_gram40_right_eq : splitChild? row30328Orientation.signs box30328_2_gram40_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram40_right := by decide +kernel

private def box30328_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram40_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_2_gram41_run0 : Option (Grid 12) := box30328_2_gram41_run0Rows.map Grid.ofRows
private theorem box30328_2_gram41_run0_eq : (box30328_2_gram40_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_2_gram41_run0 := by decide +kernel

private theorem box30328_2_gram41_run : box30328_2_gram40_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_2_gram41_run0 :=
  box30328_2_gram41_run0_eq

private def box30328_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram41_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram41_left : Option (Grid 12) := box30328_2_gram41_leftRows.map Grid.ofRows
private theorem box30328_2_gram41_left_eq : splitChild? row30328Orientation.signs box30328_2_gram41_run0 0 0 0 7 (133219048460435) false = box30328_2_gram41_left := by decide +kernel

private def box30328_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram41_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram41_right : Option (Grid 12) := box30328_2_gram41_rightRows.map Grid.ofRows
private theorem box30328_2_gram41_right_eq : splitChild? row30328Orientation.signs box30328_2_gram41_run0 0 0 0 7 (133219048460435) true = box30328_2_gram41_right := by decide +kernel

private def box30328_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram41_left.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a0ba5071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_2_gram42_run0 : Option (Grid 12) := box30328_2_gram42_run0Rows.map Grid.ofRows
private theorem box30328_2_gram42_run0_eq : (box30328_2_gram41_left.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a0ba5071203120b073b3a2a372a07232707250)) = box30328_2_gram42_run0 := by decide +kernel

private theorem box30328_2_gram42_run : box30328_2_gram41_left.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a0ba5071203120b073b3a2a372a07232707250) = box30328_2_gram42_run0 :=
  box30328_2_gram42_run0_eq

def box30328_2_gram42 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a0ba5071203120b073b3a2a372a07232707250
private theorem box30328_2_gram42_checked : box30328_2_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram42_run (by decide +kernel)

private def box30328_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_2_gram43_run0 : Option (Grid 12) := box30328_2_gram43_run0Rows.map Grid.ofRows
private theorem box30328_2_gram43_run0_eq : (box30328_2_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230)) = box30328_2_gram43_run0 := by decide +kernel

private theorem box30328_2_gram43_run : box30328_2_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230) = box30328_2_gram43_run0 :=
  box30328_2_gram43_run0_eq

def box30328_2_gram43 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230
private theorem box30328_2_gram43_checked : box30328_2_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram43_run (by decide +kernel)

def box30328_2_gram41 : Tree 12 := .split 1 0xba75 0 7 (133219048460435) box30328_2_gram42 box30328_2_gram43
private theorem box30328_2_gram41_checked : box30328_2_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram41_run box30328_2_gram41_left_eq box30328_2_gram41_right_eq box30328_2_gram42_checked box30328_2_gram43_checked

private theorem box30328_2_gram44_run : box30328_2_gram40_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram40_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram40_right

private def box30328_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram40_right 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram44_left : Option (Grid 12) := box30328_2_gram44_leftRows.map Grid.ofRows
private theorem box30328_2_gram44_left_eq : splitChild? row30328Orientation.signs box30328_2_gram40_right 0 0 0 7 (133219048460435) false = box30328_2_gram44_left := by decide +kernel

private def box30328_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram40_right 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram44_right : Option (Grid 12) := box30328_2_gram44_rightRows.map Grid.ofRows
private theorem box30328_2_gram44_right_eq : splitChild? row30328Orientation.signs box30328_2_gram40_right 0 0 0 7 (133219048460435) true = box30328_2_gram44_right := by decide +kernel

private def box30328_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_2_gram45_run0 : Option (Grid 12) := box30328_2_gram45_run0Rows.map Grid.ofRows
private theorem box30328_2_gram45_run0_eq : (box30328_2_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_2_gram45_run0 := by decide +kernel

private theorem box30328_2_gram45_run : box30328_2_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_2_gram45_run0 :=
  box30328_2_gram45_run0_eq

def box30328_2_gram45 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_2_gram45_checked : box30328_2_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram45_run (by decide +kernel)

private def box30328_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230))).map Grid.toRows)
private def box30328_2_gram46_run0 : Option (Grid 12) := box30328_2_gram46_run0Rows.map Grid.ofRows
private theorem box30328_2_gram46_run0_eq : (box30328_2_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230)) = box30328_2_gram46_run0 := by decide +kernel

private theorem box30328_2_gram46_run : box30328_2_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230) = box30328_2_gram46_run0 :=
  box30328_2_gram46_run0_eq

def box30328_2_gram46 : Tree 12 := .close 7 0x70a5a075a072a052a27072507230
private theorem box30328_2_gram46_checked : box30328_2_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram46_run (by decide +kernel)

def box30328_2_gram44 : Tree 12 := .split 0 0x0 0 7 (133219048460435) box30328_2_gram45 box30328_2_gram46
private theorem box30328_2_gram44_checked : box30328_2_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram44_run box30328_2_gram44_left_eq box30328_2_gram44_right_eq box30328_2_gram45_checked box30328_2_gram46_checked

def box30328_2_gram40 : Tree 12 := .split 9 0x50212150502121505021215050212150a052 5 7 (-158296614247601) box30328_2_gram41 box30328_2_gram44
private theorem box30328_2_gram40_checked : box30328_2_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram40_run box30328_2_gram40_left_eq box30328_2_gram40_right_eq box30328_2_gram41_checked box30328_2_gram44_checked

private def box30328_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram39_right.bind (run row30328Orientation.signs 16 0x50212150a073a37250213270215072a6a6725021215072a6a672502121507230))).map Grid.toRows)
private def box30328_2_gram47_run0 : Option (Grid 12) := box30328_2_gram47_run0Rows.map Grid.ofRows
private theorem box30328_2_gram47_run0_eq : (box30328_2_gram39_right.bind (run row30328Orientation.signs 16 0x50212150a073a37250213270215072a6a6725021215072a6a672502121507230)) = box30328_2_gram47_run0 := by decide +kernel

private theorem box30328_2_gram47_run : box30328_2_gram39_right.bind (run row30328Orientation.signs 16 0x50212150a073a37250213270215072a6a6725021215072a6a672502121507230) = box30328_2_gram47_run0 :=
  box30328_2_gram47_run0_eq

private def box30328_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram47_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram47_left : Option (Grid 12) := box30328_2_gram47_leftRows.map Grid.ofRows
private theorem box30328_2_gram47_left_eq : splitChild? row30328Orientation.signs box30328_2_gram47_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram47_left := by decide +kernel

private def box30328_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram47_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram47_right : Option (Grid 12) := box30328_2_gram47_rightRows.map Grid.ofRows
private theorem box30328_2_gram47_right_eq : splitChild? row30328Orientation.signs box30328_2_gram47_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram47_right := by decide +kernel

private def box30328_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram47_left.bind (run row30328Orientation.signs 4 0x723032a7a3727250))).map Grid.toRows)
private def box30328_2_gram48_run0 : Option (Grid 12) := box30328_2_gram48_run0Rows.map Grid.ofRows
private theorem box30328_2_gram48_run0_eq : (box30328_2_gram47_left.bind (run row30328Orientation.signs 4 0x723032a7a3727250)) = box30328_2_gram48_run0 := by decide +kernel

private theorem box30328_2_gram48_run : box30328_2_gram47_left.bind (run row30328Orientation.signs 4 0x723032a7a3727250) = box30328_2_gram48_run0 :=
  box30328_2_gram48_run0_eq

def box30328_2_gram48 : Tree 12 := .close 4 0x723032a7a3727250
private theorem box30328_2_gram48_checked : box30328_2_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram48_run (by decide +kernel)

private theorem box30328_2_gram49_run : box30328_2_gram47_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram47_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram47_right

private def box30328_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram47_right 0 0 0 7 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram49_left : Option (Grid 12) := box30328_2_gram49_leftRows.map Grid.ofRows
private theorem box30328_2_gram49_left_eq : splitChild? row30328Orientation.signs box30328_2_gram47_right 0 0 0 7 (180634374152753) false = box30328_2_gram49_left := by decide +kernel

private def box30328_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram47_right 0 0 0 7 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram49_right : Option (Grid 12) := box30328_2_gram49_rightRows.map Grid.ofRows
private theorem box30328_2_gram49_right_eq : splitChild? row30328Orientation.signs box30328_2_gram47_right 0 0 0 7 (180634374152753) true = box30328_2_gram49_right := by decide +kernel

private def box30328_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250))).map Grid.toRows)
private def box30328_2_gram50_run0 : Option (Grid 12) := box30328_2_gram50_run0Rows.map Grid.ofRows
private theorem box30328_2_gram50_run0_eq : (box30328_2_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250)) = box30328_2_gram50_run0 := by decide +kernel

private theorem box30328_2_gram50_run : box30328_2_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250) = box30328_2_gram50_run0 :=
  box30328_2_gram50_run0_eq

def box30328_2_gram50 : Tree 12 := .close 9 0x73507530532053a732a7a372a27032707250
private theorem box30328_2_gram50_checked : box30328_2_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram50_run (by decide +kernel)

private def box30328_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_2_gram51_run0 : Option (Grid 12) := box30328_2_gram51_run0Rows.map Grid.ofRows
private theorem box30328_2_gram51_run0_eq : (box30328_2_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_2_gram51_run0 := by decide +kernel

private theorem box30328_2_gram51_run : box30328_2_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_2_gram51_run0 :=
  box30328_2_gram51_run0_eq

def box30328_2_gram51 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_2_gram51_checked : box30328_2_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram51_run (by decide +kernel)

def box30328_2_gram49 : Tree 12 := .split 0 0x0 0 7 (180634374152753) box30328_2_gram50 box30328_2_gram51
private theorem box30328_2_gram49_checked : box30328_2_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram49_run box30328_2_gram49_left_eq box30328_2_gram49_right_eq box30328_2_gram50_checked box30328_2_gram51_checked

def box30328_2_gram47 : Tree 12 := .split 16 0x50212150a073a37250213270215072a6a6725021215072a6a672502121507230 5 7 (-158296614247601) box30328_2_gram48 box30328_2_gram49
private theorem box30328_2_gram47_checked : box30328_2_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram47_run box30328_2_gram47_left_eq box30328_2_gram47_right_eq box30328_2_gram48_checked box30328_2_gram49_checked

def box30328_2_gram39 : Tree 12 := .split 1 0xb051 0 7 (156926711306594) box30328_2_gram40 box30328_2_gram47
private theorem box30328_2_gram39_checked : box30328_2_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram39_run box30328_2_gram39_left_eq box30328_2_gram39_right_eq box30328_2_gram40_checked box30328_2_gram47_checked

private theorem box30328_2_gram52_run : box30328_2_gram38_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram38_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram38_right

private def box30328_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram38_right 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram52_left : Option (Grid 12) := box30328_2_gram52_leftRows.map Grid.ofRows
private theorem box30328_2_gram52_left_eq : splitChild? row30328Orientation.signs box30328_2_gram38_right 0 0 0 7 (156926711306594) false = box30328_2_gram52_left := by decide +kernel

private def box30328_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram38_right 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram52_right : Option (Grid 12) := box30328_2_gram52_rightRows.map Grid.ofRows
private theorem box30328_2_gram52_right_eq : splitChild? row30328Orientation.signs box30328_2_gram38_right 0 0 0 7 (156926711306594) true = box30328_2_gram52_right := by decide +kernel

private def box30328_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_2_gram53_run0 : Option (Grid 12) := box30328_2_gram53_run0Rows.map Grid.ofRows
private theorem box30328_2_gram53_run0_eq : (box30328_2_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_2_gram53_run0 := by decide +kernel

private theorem box30328_2_gram53_run : box30328_2_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_2_gram53_run0 :=
  box30328_2_gram53_run0_eq

private def box30328_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram53_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram53_left : Option (Grid 12) := box30328_2_gram53_leftRows.map Grid.ofRows
private theorem box30328_2_gram53_left_eq : splitChild? row30328Orientation.signs box30328_2_gram53_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram53_left := by decide +kernel

private def box30328_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram53_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram53_right : Option (Grid 12) := box30328_2_gram53_rightRows.map Grid.ofRows
private theorem box30328_2_gram53_right_eq : splitChild? row30328Orientation.signs box30328_2_gram53_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram53_right := by decide +kernel

private def box30328_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_2_gram54_run0 : Option (Grid 12) := box30328_2_gram54_run0Rows.map Grid.ofRows
private theorem box30328_2_gram54_run0_eq : (box30328_2_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_2_gram54_run0 := by decide +kernel

private theorem box30328_2_gram54_run : box30328_2_gram53_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_2_gram54_run0 :=
  box30328_2_gram54_run0_eq

private def box30328_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram54_run0 0 0 0 5 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram54_left : Option (Grid 12) := box30328_2_gram54_leftRows.map Grid.ofRows
private theorem box30328_2_gram54_left_eq : splitChild? row30328Orientation.signs box30328_2_gram54_run0 0 0 0 5 (85803722768117) false = box30328_2_gram54_left := by decide +kernel

private def box30328_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram54_run0 0 0 0 5 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram54_right : Option (Grid 12) := box30328_2_gram54_rightRows.map Grid.ofRows
private theorem box30328_2_gram54_right_eq : splitChild? row30328Orientation.signs box30328_2_gram54_run0 0 0 0 5 (85803722768117) true = box30328_2_gram54_right := by decide +kernel

private def box30328_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_2_gram55_run0 : Option (Grid 12) := box30328_2_gram55_run0Rows.map Grid.ofRows
private theorem box30328_2_gram55_run0_eq : (box30328_2_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_2_gram55_run0 := by decide +kernel

private theorem box30328_2_gram55_run : box30328_2_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_2_gram55_run0 :=
  box30328_2_gram55_run0_eq

private def box30328_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram55_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram55_left : Option (Grid 12) := box30328_2_gram55_leftRows.map Grid.ofRows
private theorem box30328_2_gram55_left_eq : splitChild? row30328Orientation.signs box30328_2_gram55_run0 0 0 0 7 (133219048460435) false = box30328_2_gram55_left := by decide +kernel

private def box30328_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram55_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram55_right : Option (Grid 12) := box30328_2_gram55_rightRows.map Grid.ofRows
private theorem box30328_2_gram55_right_eq : splitChild? row30328Orientation.signs box30328_2_gram55_run0 0 0 0 7 (133219048460435) true = box30328_2_gram55_right := by decide +kernel

private def box30328_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram55_left.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376a0726072a05172a0a12063b8b376a072a05172a063708650a1206572a0726072a05172a0a120a072a05172a0a120a07272a0a07272a0a07272a06372a0723270))).map Grid.toRows)
private def box30328_2_gram56_run0 : Option (Grid 12) := box30328_2_gram56_run0Rows.map Grid.ofRows
private theorem box30328_2_gram56_run0_eq : (box30328_2_gram55_left.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376a0726072a05172a0a12063b8b376a072a05172a063708650a1206572a0726072a05172a0a120a072a05172a0a120a07272a0a07272a0a07272a06372a0723270)) = box30328_2_gram56_run0 := by decide +kernel

private def box30328_2_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram56_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376))).map Grid.toRows)
private def box30328_2_gram56_run32 : Option (Grid 12) := box30328_2_gram56_run32Rows.map Grid.ofRows
private theorem box30328_2_gram56_run32_eq : (box30328_2_gram56_run0.bind (run row30328Orientation.signs 32 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376)) = box30328_2_gram56_run32 := by decide +kernel

private def box30328_2_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram56_run32.bind (run row30328Orientation.signs 5 0xb073a372a072b052a051))).map Grid.toRows)
private def box30328_2_gram56_run64 : Option (Grid 12) := box30328_2_gram56_run64Rows.map Grid.ofRows
private theorem box30328_2_gram56_run64_eq : (box30328_2_gram56_run32.bind (run row30328Orientation.signs 5 0xb073a372a072b052a051)) = box30328_2_gram56_run64 := by decide +kernel

private theorem box30328_2_gram56_run : box30328_2_gram55_left.bind (run row30328Orientation.signs 69 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376a0726072a05172a0a12063b8b376a072a05172a063708650a1206572a0726072a05172a0a120a072a05172a0a120a07272a0a07272a0a07272a06372a0723270) = box30328_2_gram56_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376a0726072a05172a0a12063b8b376a072a05172a063708650a1206572a0726072a05172a0a120a072a05172a0a120a07272a0a07272a0a07272a06372a0723270 box30328_2_gram56_run0_eq (run_from_eq row30328Orientation.signs 32 5 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376 box30328_2_gram56_run32_eq (box30328_2_gram56_run64_eq))

private def box30328_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram56_run64 0 0 5 7 (-181319325623257) false).map Grid.toRows)
private def box30328_2_gram56_left : Option (Grid 12) := box30328_2_gram56_leftRows.map Grid.ofRows
private theorem box30328_2_gram56_left_eq : splitChild? row30328Orientation.signs box30328_2_gram56_run64 0 0 5 7 (-181319325623257) false = box30328_2_gram56_left := by decide +kernel

private def box30328_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram56_run64 0 0 5 7 (-181319325623257) true).map Grid.toRows)
private def box30328_2_gram56_right : Option (Grid 12) := box30328_2_gram56_rightRows.map Grid.ofRows
private theorem box30328_2_gram56_right_eq : splitChild? row30328Orientation.signs box30328_2_gram56_run64 0 0 5 7 (-181319325623257) true = box30328_2_gram56_right := by decide +kernel

private def box30328_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram56_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b731b772b571a58653637265b0a1b0b350713053203120b310b210321063b853b731b772b571a5ba75b073b052b3a0a12071203120b210))).map Grid.toRows)
private def box30328_2_gram57_run0 : Option (Grid 12) := box30328_2_gram57_run0Rows.map Grid.ofRows
private theorem box30328_2_gram57_run0_eq : (box30328_2_gram56_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b731b772b571a58653637265b0a1b0b350713053203120b310b210321063b853b731b772b571a5ba75b073b052b3a0a12071203120b210)) = box30328_2_gram57_run0 := by decide +kernel

private def box30328_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram57_run0.bind (run row30328Orientation.signs 3 0x865363727632))).map Grid.toRows)
private def box30328_2_gram57_run32 : Option (Grid 12) := box30328_2_gram57_run32Rows.map Grid.ofRows
private theorem box30328_2_gram57_run32_eq : (box30328_2_gram57_run0.bind (run row30328Orientation.signs 3 0x865363727632)) = box30328_2_gram57_run32 := by decide +kernel

private theorem box30328_2_gram57_run : box30328_2_gram56_left.bind (run row30328Orientation.signs 35 0x86536372763265325320321063b853b731b772b571a58653637265b0a1b0b350713053203120b310b210321063b853b731b772b571a5ba75b073b052b3a0a12071203120b210) = box30328_2_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x86536372763265325320321063b853b731b772b571a58653637265b0a1b0b350713053203120b310b210321063b853b731b772b571a5ba75b073b052b3a0a12071203120b210 box30328_2_gram57_run0_eq (box30328_2_gram57_run32_eq)

def box30328_2_gram57 : Tree 12 := .close 35 0x86536372763265325320321063b853b731b772b571a58653637265b0a1b0b350713053203120b310b210321063b853b731b772b571a5ba75b073b052b3a0a12071203120b210
private theorem box30328_2_gram57_checked : box30328_2_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram57_run (by decide +kernel)

private def box30328_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram56_right.bind (run row30328Orientation.signs 10 0xa2707250723050b7a0b570b5ba75b075b073b3a0))).map Grid.toRows)
private def box30328_2_gram58_run0 : Option (Grid 12) := box30328_2_gram58_run0Rows.map Grid.ofRows
private theorem box30328_2_gram58_run0_eq : (box30328_2_gram56_right.bind (run row30328Orientation.signs 10 0xa2707250723050b7a0b570b5ba75b075b073b3a0)) = box30328_2_gram58_run0 := by decide +kernel

private theorem box30328_2_gram58_run : box30328_2_gram56_right.bind (run row30328Orientation.signs 10 0xa2707250723050b7a0b570b5ba75b075b073b3a0) = box30328_2_gram58_run0 :=
  box30328_2_gram58_run0_eq

def box30328_2_gram58 : Tree 12 := .close 10 0xa2707250723050b7a0b570b5ba75b075b073b3a0
private theorem box30328_2_gram58_checked : box30328_2_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram58_run (by decide +kernel)

def box30328_2_gram56 : Tree 12 := .split 69 0xb073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072a05172a06370a120b376a0726072a05172a0a12063b8b376a072a05172a063708650a1206572a0726072a05172a0a120a072a05172a0a120a07272a0a07272a0a07272a06372a0723270 5 7 (-181319325623257) box30328_2_gram57 box30328_2_gram58
private theorem box30328_2_gram56_checked : box30328_2_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram56_run box30328_2_gram56_left_eq box30328_2_gram56_right_eq box30328_2_gram57_checked box30328_2_gram58_checked

private def box30328_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram55_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a37261726072b3a072a032a0865063b871a5b0736572a372a0726072b052a132b3a072a0865071203120b210b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_2_gram59_run0 : Option (Grid 12) := box30328_2_gram59_run0Rows.map Grid.ofRows
private theorem box30328_2_gram59_run0_eq : (box30328_2_gram55_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a37261726072b3a072a032a0865063b871a5b0736572a372a0726072b052a132b3a072a0865071203120b210b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_2_gram59_run0 := by decide +kernel

private def box30328_2_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram59_run0.bind (run row30328Orientation.signs 32 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a3726172))).map Grid.toRows)
private def box30328_2_gram59_run32 : Option (Grid 12) := box30328_2_gram59_run32Rows.map Grid.ofRows
private theorem box30328_2_gram59_run32_eq : (box30328_2_gram59_run0.bind (run row30328Orientation.signs 32 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a3726172)) = box30328_2_gram59_run32 := by decide +kernel

private theorem box30328_2_gram59_run : box30328_2_gram55_right.bind (run row30328Orientation.signs 64 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a37261726072b3a072a032a0865063b871a5b0736572a372a0726072b052a132b3a072a0865071203120b210b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_2_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a37261726072b3a072a032a0865063b871a5b0736572a372a0726072b052a132b3a072a0865071203120b210b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_2_gram59_run0_eq (box30328_2_gram59_run32_eq)

def box30328_2_gram59 : Tree 12 := .close 64 0x5320321053b731b7327671a56385658371638653637275626152a132b36165b06370327072607620532061203120321063b853b731b7b07360736572a37261726072b3a072a032a0865063b871a5b0736572a372a0726072b052a132b3a072a0865071203120b210b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_2_gram59_checked : box30328_2_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram59_run (by decide +kernel)

def box30328_2_gram55 : Tree 12 := .split 2 0xb0522150 0 7 (133219048460435) box30328_2_gram56 box30328_2_gram59
private theorem box30328_2_gram55_checked : box30328_2_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram55_run box30328_2_gram55_left_eq box30328_2_gram55_right_eq box30328_2_gram56_checked box30328_2_gram59_checked

private def box30328_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram54_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_2_gram60_run0 : Option (Grid 12) := box30328_2_gram60_run0Rows.map Grid.ofRows
private theorem box30328_2_gram60_run0_eq : (box30328_2_gram54_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_2_gram60_run0 := by decide +kernel

private theorem box30328_2_gram60_run : box30328_2_gram54_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_2_gram60_run0 :=
  box30328_2_gram60_run0_eq

private def box30328_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram60_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram60_left : Option (Grid 12) := box30328_2_gram60_leftRows.map Grid.ofRows
private theorem box30328_2_gram60_left_eq : splitChild? row30328Orientation.signs box30328_2_gram60_run0 0 0 0 7 (133219048460435) false = box30328_2_gram60_left := by decide +kernel

private def box30328_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram60_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram60_right : Option (Grid 12) := box30328_2_gram60_rightRows.map Grid.ofRows
private theorem box30328_2_gram60_right_eq : splitChild? row30328Orientation.signs box30328_2_gram60_run0 0 0 0 7 (133219048460435) true = box30328_2_gram60_right := by decide +kernel

private def box30328_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram60_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a07272a06372a07232707120))).map Grid.toRows)
private def box30328_2_gram61_run0 : Option (Grid 12) := box30328_2_gram61_run0Rows.map Grid.ofRows
private theorem box30328_2_gram61_run0_eq : (box30328_2_gram60_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a07272a06372a07232707120)) = box30328_2_gram61_run0 := by decide +kernel

private def box30328_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram61_run0.bind (run row30328Orientation.signs 29 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120))).map Grid.toRows)
private def box30328_2_gram61_run32 : Option (Grid 12) := box30328_2_gram61_run32Rows.map Grid.ofRows
private theorem box30328_2_gram61_run32_eq : (box30328_2_gram61_run0.bind (run row30328Orientation.signs 29 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120)) = box30328_2_gram61_run32 := by decide +kernel

private theorem box30328_2_gram61_run : box30328_2_gram60_left.bind (run row30328Orientation.signs 61 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a07272a06372a07232707120) = box30328_2_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a07272a06372a07232707120 box30328_2_gram61_run0_eq (box30328_2_gram61_run32_eq)

def box30328_2_gram61 : Tree 12 := .close 61 0x7063605263b865838653637265b05320321063b853b731b771a5b073b3a072a08650a120b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a07272a06372a07232707120
private theorem box30328_2_gram61_checked : box30328_2_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram61_run (by decide +kernel)

private def box30328_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram60_right.bind (run row30328Orientation.signs 30 0x763063b886b0b3a086506520b07360736072b052b3a072a0b21063b8b073a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_2_gram62_run0 : Option (Grid 12) := box30328_2_gram62_run0Rows.map Grid.ofRows
private theorem box30328_2_gram62_run0_eq : (box30328_2_gram60_right.bind (run row30328Orientation.signs 30 0x763063b886b0b3a086506520b07360736072b052b3a072a0b21063b8b073a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230)) = box30328_2_gram62_run0 := by decide +kernel

private theorem box30328_2_gram62_run : box30328_2_gram60_right.bind (run row30328Orientation.signs 30 0x763063b886b0b3a086506520b07360736072b052b3a072a0b21063b8b073a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230) = box30328_2_gram62_run0 :=
  box30328_2_gram62_run0_eq

def box30328_2_gram62 : Tree 12 := .close 30 0x763063b886b0b3a086506520b07360736072b052b3a072a0b21063b8b073a072b3a072a08650b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_2_gram62_checked : box30328_2_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram62_run (by decide +kernel)

def box30328_2_gram60 : Tree 12 := .split 2 0xb0522150 0 7 (133219048460435) box30328_2_gram61 box30328_2_gram62
private theorem box30328_2_gram60_checked : box30328_2_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram60_run box30328_2_gram60_left_eq box30328_2_gram60_right_eq box30328_2_gram61_checked box30328_2_gram62_checked

def box30328_2_gram54 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (85803722768117) box30328_2_gram55 box30328_2_gram60
private theorem box30328_2_gram54_checked : box30328_2_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram54_run box30328_2_gram54_left_eq box30328_2_gram54_right_eq box30328_2_gram55_checked box30328_2_gram60_checked

private def box30328_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_2_gram63_run0 : Option (Grid 12) := box30328_2_gram63_run0Rows.map Grid.ofRows
private theorem box30328_2_gram63_run0_eq : (box30328_2_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_2_gram63_run0 := by decide +kernel

private theorem box30328_2_gram63_run : box30328_2_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_2_gram63_run0 :=
  box30328_2_gram63_run0_eq

private def box30328_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram63_run0 0 0 0 5 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram63_left : Option (Grid 12) := box30328_2_gram63_leftRows.map Grid.ofRows
private theorem box30328_2_gram63_left_eq : splitChild? row30328Orientation.signs box30328_2_gram63_run0 0 0 0 5 (85803722768117) false = box30328_2_gram63_left := by decide +kernel

private def box30328_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram63_run0 0 0 0 5 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram63_right : Option (Grid 12) := box30328_2_gram63_rightRows.map Grid.ofRows
private theorem box30328_2_gram63_right_eq : splitChild? row30328Orientation.signs box30328_2_gram63_run0 0 0 0 5 (85803722768117) true = box30328_2_gram63_right := by decide +kernel

private def box30328_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_2_gram64_run0 : Option (Grid 12) := box30328_2_gram64_run0Rows.map Grid.ofRows
private theorem box30328_2_gram64_run0_eq : (box30328_2_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_2_gram64_run0 := by decide +kernel

private theorem box30328_2_gram64_run : box30328_2_gram63_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_2_gram64_run0 :=
  box30328_2_gram64_run0_eq

private def box30328_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram64_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram64_left : Option (Grid 12) := box30328_2_gram64_leftRows.map Grid.ofRows
private theorem box30328_2_gram64_left_eq : splitChild? row30328Orientation.signs box30328_2_gram64_run0 0 0 0 7 (133219048460435) false = box30328_2_gram64_left := by decide +kernel

private def box30328_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram64_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram64_right : Option (Grid 12) := box30328_2_gram64_rightRows.map Grid.ofRows
private theorem box30328_2_gram64_right_eq : splitChild? row30328Orientation.signs box30328_2_gram64_run0 0 0 0 7 (133219048460435) true = box30328_2_gram64_right := by decide +kernel

private def box30328_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram64_left.bind (run row30328Orientation.signs 32 0x75305320321031b753a7b3a571a5a372a1723270532071203120721053a771a5a37272a0a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0))).map Grid.toRows)
private def box30328_2_gram65_run0 : Option (Grid 12) := box30328_2_gram65_run0Rows.map Grid.ofRows
private theorem box30328_2_gram65_run0_eq : (box30328_2_gram64_left.bind (run row30328Orientation.signs 32 0x75305320321031b753a7b3a571a5a372a1723270532071203120721053a771a5a37272a0a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0)) = box30328_2_gram65_run0 := by decide +kernel

private theorem box30328_2_gram65_run : box30328_2_gram64_left.bind (run row30328Orientation.signs 32 0x75305320321031b753a7b3a571a5a372a1723270532071203120721053a771a5a37272a0a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0) = box30328_2_gram65_run0 :=
  box30328_2_gram65_run0_eq

def box30328_2_gram65 : Tree 12 := .close 32 0x75305320321031b753a7b3a571a5a372a1723270532071203120721053a771a5a37272a0a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0
private theorem box30328_2_gram65_checked : box30328_2_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram64_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram65_run (by decide +kernel)

private def box30328_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230))).map Grid.toRows)
private def box30328_2_gram66_run0 : Option (Grid 12) := box30328_2_gram66_run0Rows.map Grid.ofRows
private theorem box30328_2_gram66_run0_eq : (box30328_2_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230)) = box30328_2_gram66_run0 := by decide +kernel

private theorem box30328_2_gram66_run : box30328_2_gram64_right.bind (run row30328Orientation.signs 31 0x50737053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230) = box30328_2_gram66_run0 :=
  box30328_2_gram66_run0_eq

def box30328_2_gram66 : Tree 12 := .close 31 0x50737053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230
private theorem box30328_2_gram66_checked : box30328_2_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram66_run (by decide +kernel)

def box30328_2_gram64 : Tree 12 := .split 2 0xa0b52150 0 7 (133219048460435) box30328_2_gram65 box30328_2_gram66
private theorem box30328_2_gram64_checked : box30328_2_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram63_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram64_run box30328_2_gram64_left_eq box30328_2_gram64_right_eq box30328_2_gram65_checked box30328_2_gram66_checked

private def box30328_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram63_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_2_gram67_run0 : Option (Grid 12) := box30328_2_gram67_run0Rows.map Grid.ofRows
private theorem box30328_2_gram67_run0_eq : (box30328_2_gram63_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_2_gram67_run0 := by decide +kernel

private theorem box30328_2_gram67_run : box30328_2_gram63_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_2_gram67_run0 :=
  box30328_2_gram67_run0_eq

private def box30328_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram67_run0 0 0 0 7 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram67_left : Option (Grid 12) := box30328_2_gram67_leftRows.map Grid.ofRows
private theorem box30328_2_gram67_left_eq : splitChild? row30328Orientation.signs box30328_2_gram67_run0 0 0 0 7 (133219048460435) false = box30328_2_gram67_left := by decide +kernel

private def box30328_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram67_run0 0 0 0 7 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram67_right : Option (Grid 12) := box30328_2_gram67_rightRows.map Grid.ofRows
private theorem box30328_2_gram67_right_eq : splitChild? row30328Orientation.signs box30328_2_gram67_run0 0 0 0 7 (133219048460435) true = box30328_2_gram67_right := by decide +kernel

private def box30328_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram67_left.bind (run row30328Orientation.signs 32 0x652060b8658786758075b07350738753805370536072b352b05253705320321031b753a7b3a571a5a37232a05320a1207210321053a771a5a372a1723172a072b2713270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_2_gram68_run0 : Option (Grid 12) := box30328_2_gram68_run0Rows.map Grid.ofRows
private theorem box30328_2_gram68_run0_eq : (box30328_2_gram67_left.bind (run row30328Orientation.signs 32 0x652060b8658786758075b07350738753805370536072b352b05253705320321031b753a7b3a571a5a37232a05320a1207210321053a771a5a372a1723172a072b2713270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_2_gram68_run0 := by decide +kernel

private def box30328_2_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram68_run0.bind (run row30328Orientation.signs 15 0x652060b8658786758075b07350738753805370536072b352b05253705320))).map Grid.toRows)
private def box30328_2_gram68_run32 : Option (Grid 12) := box30328_2_gram68_run32Rows.map Grid.ofRows
private theorem box30328_2_gram68_run32_eq : (box30328_2_gram68_run0.bind (run row30328Orientation.signs 15 0x652060b8658786758075b07350738753805370536072b352b05253705320)) = box30328_2_gram68_run32 := by decide +kernel

private theorem box30328_2_gram68_run : box30328_2_gram67_left.bind (run row30328Orientation.signs 47 0x652060b8658786758075b07350738753805370536072b352b05253705320321031b753a7b3a571a5a37232a05320a1207210321053a771a5a372a1723172a072b2713270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_2_gram68_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x652060b8658786758075b07350738753805370536072b352b05253705320321031b753a7b3a571a5a37232a05320a1207210321053a771a5a372a1723172a072b2713270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120 box30328_2_gram68_run0_eq (box30328_2_gram68_run32_eq)

def box30328_2_gram68 : Tree 12 := .close 47 0x652060b8658786758075b07350738753805370536072b352b05253705320321031b753a7b3a571a5a37232a05320a1207210321053a771a5a372a1723172a072b2713270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120
private theorem box30328_2_gram68_checked : box30328_2_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram68_run (by decide +kernel)

private def box30328_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram67_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8b3a5b07380536572a372a07272a032708650532053a7b3766572a372a072607272a063703270a072607272a06372a07272a07120a0738073a072327072507230))).map Grid.toRows)
private def box30328_2_gram69_run0 : Option (Grid 12) := box30328_2_gram69_run0Rows.map Grid.ofRows
private theorem box30328_2_gram69_run0_eq : (box30328_2_gram67_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8b3a5b07380536572a372a07272a032708650532053a7b3766572a372a072607272a063703270a072607272a06372a07272a07120a0738073a072327072507230)) = box30328_2_gram69_run0 := by decide +kernel

private def box30328_2_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram69_run0.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8))).map Grid.toRows)
private def box30328_2_gram69_run32 : Option (Grid 12) := box30328_2_gram69_run32Rows.map Grid.ofRows
private theorem box30328_2_gram69_run32_eq : (box30328_2_gram69_run0.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8)) = box30328_2_gram69_run32 := by decide +kernel

private def box30328_2_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram69_run32.bind (run row30328Orientation.signs 6 0x763063b860b880b6b3a5b073))).map Grid.toRows)
private def box30328_2_gram69_run64 : Option (Grid 12) := box30328_2_gram69_run64Rows.map Grid.ofRows
private theorem box30328_2_gram69_run64_eq : (box30328_2_gram69_run32.bind (run row30328Orientation.signs 6 0x763063b860b880b6b3a5b073)) = box30328_2_gram69_run64 := by decide +kernel

private theorem box30328_2_gram69_run : box30328_2_gram67_right.bind (run row30328Orientation.signs 70 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8b3a5b07380536572a372a07272a032708650532053a7b3766572a372a072607272a063703270a072607272a06372a07272a07120a0738073a072327072507230) = box30328_2_gram69_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8b3a5b07380536572a372a07272a032708650532053a7b3766572a372a072607272a063703270a072607272a06372a07272a07120a0738073a072327072507230 box30328_2_gram69_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8 box30328_2_gram69_run32_eq (box30328_2_gram69_run64_eq))

def box30328_2_gram69 : Tree 12 := .close 70 0x763063b860b880b6b3a5b073607386538053a37263726072b352b052653272a065205320b210321063b831b753a7b3a571a5b0736073a372a0726072b05272a032a086505320a120b21063b8b3a5b07380536572a372a07272a032708650532053a7b3766572a372a072607272a063703270a072607272a06372a07272a07120a0738073a072327072507230
private theorem box30328_2_gram69_checked : box30328_2_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram69_run (by decide +kernel)

def box30328_2_gram67 : Tree 12 := .split 1 0x2150 0 7 (133219048460435) box30328_2_gram68 box30328_2_gram69
private theorem box30328_2_gram67_checked : box30328_2_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram63_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram67_run box30328_2_gram67_left_eq box30328_2_gram67_right_eq box30328_2_gram68_checked box30328_2_gram69_checked

def box30328_2_gram63 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (85803722768117) box30328_2_gram64 box30328_2_gram67
private theorem box30328_2_gram63_checked : box30328_2_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram53_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram63_run box30328_2_gram63_left_eq box30328_2_gram63_right_eq box30328_2_gram64_checked box30328_2_gram67_checked

def box30328_2_gram53 : Tree 12 := .split 2 0xb0838073 5 7 (-158296614247601) box30328_2_gram54 box30328_2_gram63
private theorem box30328_2_gram53_checked : box30328_2_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram53_run box30328_2_gram53_left_eq box30328_2_gram53_right_eq box30328_2_gram54_checked box30328_2_gram63_checked

private def box30328_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230))).map Grid.toRows)
private def box30328_2_gram70_run0 : Option (Grid 12) := box30328_2_gram70_run0Rows.map Grid.ofRows
private theorem box30328_2_gram70_run0_eq : (box30328_2_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230)) = box30328_2_gram70_run0 := by decide +kernel

private theorem box30328_2_gram70_run : box30328_2_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230) = box30328_2_gram70_run0 :=
  box30328_2_gram70_run0_eq

private def box30328_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram70_run0 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram70_left : Option (Grid 12) := box30328_2_gram70_leftRows.map Grid.ofRows
private theorem box30328_2_gram70_left_eq : splitChild? row30328Orientation.signs box30328_2_gram70_run0 0 0 5 7 (-158296614247601) false = box30328_2_gram70_left := by decide +kernel

private def box30328_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram70_run0 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram70_right : Option (Grid 12) := box30328_2_gram70_rightRows.map Grid.ofRows
private theorem box30328_2_gram70_right_eq : splitChild? row30328Orientation.signs box30328_2_gram70_run0 0 0 5 7 (-158296614247601) true = box30328_2_gram70_right := by decide +kernel

private def box30328_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram70_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5))).map Grid.toRows)
private def box30328_2_gram71_run0 : Option (Grid 12) := box30328_2_gram71_run0Rows.map Grid.ofRows
private theorem box30328_2_gram71_run0_eq : (box30328_2_gram70_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5)) = box30328_2_gram71_run0 := by decide +kernel

private theorem box30328_2_gram71_run : box30328_2_gram70_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5) = box30328_2_gram71_run0 :=
  box30328_2_gram71_run0_eq

def box30328_2_gram71 : Tree 12 := .close 5 0x723032a7a372327072a5
private theorem box30328_2_gram71_checked : box30328_2_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram71_run (by decide +kernel)

private def box30328_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram70_right.bind (run row30328Orientation.signs 5 0xa0626072a073a3723270))).map Grid.toRows)
private def box30328_2_gram72_run0 : Option (Grid 12) := box30328_2_gram72_run0Rows.map Grid.ofRows
private theorem box30328_2_gram72_run0_eq : (box30328_2_gram70_right.bind (run row30328Orientation.signs 5 0xa0626072a073a3723270)) = box30328_2_gram72_run0 := by decide +kernel

private theorem box30328_2_gram72_run : box30328_2_gram70_right.bind (run row30328Orientation.signs 5 0xa0626072a073a3723270) = box30328_2_gram72_run0 :=
  box30328_2_gram72_run0_eq

private def box30328_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_run0 0 0 0 5 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram72_left : Option (Grid 12) := box30328_2_gram72_leftRows.map Grid.ofRows
private theorem box30328_2_gram72_left_eq : splitChild? row30328Orientation.signs box30328_2_gram72_run0 0 0 0 5 (85803722768117) false = box30328_2_gram72_left := by decide +kernel

private def box30328_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_run0 0 0 0 5 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram72_right : Option (Grid 12) := box30328_2_gram72_rightRows.map Grid.ofRows
private theorem box30328_2_gram72_right_eq : splitChild? row30328Orientation.signs box30328_2_gram72_run0 0 0 0 5 (85803722768117) true = box30328_2_gram72_right := by decide +kernel

private theorem box30328_2_gram73_run : box30328_2_gram72_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram72_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram72_left

private def box30328_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_left 0 0 0 7 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram73_left : Option (Grid 12) := box30328_2_gram73_leftRows.map Grid.ofRows
private theorem box30328_2_gram73_left_eq : splitChild? row30328Orientation.signs box30328_2_gram72_left 0 0 0 7 (180634374152753) false = box30328_2_gram73_left := by decide +kernel

private def box30328_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_left 0 0 0 7 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram73_right : Option (Grid 12) := box30328_2_gram73_rightRows.map Grid.ofRows
private theorem box30328_2_gram73_right_eq : splitChild? row30328Orientation.signs box30328_2_gram72_left 0 0 0 7 (180634374152753) true = box30328_2_gram73_right := by decide +kernel

private def box30328_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram73_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_2_gram74_run0 : Option (Grid 12) := box30328_2_gram74_run0Rows.map Grid.ofRows
private theorem box30328_2_gram74_run0_eq : (box30328_2_gram73_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_2_gram74_run0 := by decide +kernel

private theorem box30328_2_gram74_run : box30328_2_gram73_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_2_gram74_run0 :=
  box30328_2_gram74_run0_eq

def box30328_2_gram74 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_2_gram74_checked : box30328_2_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram74_run (by decide +kernel)

private def box30328_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram73_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_2_gram75_run0 : Option (Grid 12) := box30328_2_gram75_run0Rows.map Grid.ofRows
private theorem box30328_2_gram75_run0_eq : (box30328_2_gram73_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_2_gram75_run0 := by decide +kernel

private theorem box30328_2_gram75_run : box30328_2_gram73_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_2_gram75_run0 :=
  box30328_2_gram75_run0_eq

def box30328_2_gram75 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_2_gram75_checked : box30328_2_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram75_run (by decide +kernel)

def box30328_2_gram73 : Tree 12 := .split 0 0x0 0 7 (180634374152753) box30328_2_gram74 box30328_2_gram75
private theorem box30328_2_gram73_checked : box30328_2_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram73_run box30328_2_gram73_left_eq box30328_2_gram73_right_eq box30328_2_gram74_checked box30328_2_gram75_checked

private theorem box30328_2_gram76_run : box30328_2_gram72_right.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram72_right :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram72_right

private def box30328_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_right 0 0 0 7 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram76_left : Option (Grid 12) := box30328_2_gram76_leftRows.map Grid.ofRows
private theorem box30328_2_gram76_left_eq : splitChild? row30328Orientation.signs box30328_2_gram72_right 0 0 0 7 (180634374152753) false = box30328_2_gram76_left := by decide +kernel

private def box30328_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram72_right 0 0 0 7 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram76_right : Option (Grid 12) := box30328_2_gram76_rightRows.map Grid.ofRows
private theorem box30328_2_gram76_right_eq : splitChild? row30328Orientation.signs box30328_2_gram72_right 0 0 0 7 (180634374152753) true = box30328_2_gram76_right := by decide +kernel

private def box30328_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram76_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_2_gram77_run0 : Option (Grid 12) := box30328_2_gram77_run0Rows.map Grid.ofRows
private theorem box30328_2_gram77_run0_eq : (box30328_2_gram76_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_2_gram77_run0 := by decide +kernel

private theorem box30328_2_gram77_run : box30328_2_gram76_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_2_gram77_run0 :=
  box30328_2_gram77_run0_eq

def box30328_2_gram77 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_2_gram77_checked : box30328_2_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram77_run (by decide +kernel)

private def box30328_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram76_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_2_gram78_run0 : Option (Grid 12) := box30328_2_gram78_run0Rows.map Grid.ofRows
private theorem box30328_2_gram78_run0_eq : (box30328_2_gram76_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_2_gram78_run0 := by decide +kernel

private theorem box30328_2_gram78_run : box30328_2_gram76_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_2_gram78_run0 :=
  box30328_2_gram78_run0_eq

def box30328_2_gram78 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_2_gram78_checked : box30328_2_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram78_run (by decide +kernel)

def box30328_2_gram76 : Tree 12 := .split 0 0x0 0 7 (180634374152753) box30328_2_gram77 box30328_2_gram78
private theorem box30328_2_gram76_checked : box30328_2_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram76_run box30328_2_gram76_left_eq box30328_2_gram76_right_eq box30328_2_gram77_checked box30328_2_gram78_checked

def box30328_2_gram72 : Tree 12 := .split 5 0xa0626072a073a3723270 0 5 (85803722768117) box30328_2_gram73 box30328_2_gram76
private theorem box30328_2_gram72_checked : box30328_2_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram72_run box30328_2_gram72_left_eq box30328_2_gram72_right_eq box30328_2_gram73_checked box30328_2_gram76_checked

def box30328_2_gram70 : Tree 12 := .split 3 0x72a6a6727230 5 7 (-158296614247601) box30328_2_gram71 box30328_2_gram72
private theorem box30328_2_gram70_checked : box30328_2_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram70_run box30328_2_gram70_left_eq box30328_2_gram70_right_eq box30328_2_gram71_checked box30328_2_gram72_checked

def box30328_2_gram52 : Tree 12 := .split 0 0x0 0 7 (156926711306594) box30328_2_gram53 box30328_2_gram70
private theorem box30328_2_gram52_checked : box30328_2_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram52_run box30328_2_gram52_left_eq box30328_2_gram52_right_eq box30328_2_gram53_checked box30328_2_gram70_checked

def box30328_2_gram38 : Tree 12 := .split 1 0x72a5 0 5 (62096059921958) box30328_2_gram39 box30328_2_gram52
private theorem box30328_2_gram38_checked : box30328_2_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram38_run box30328_2_gram38_left_eq box30328_2_gram38_right_eq box30328_2_gram39_checked box30328_2_gram52_checked

private def box30328_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram37_right.bind (run row30328Orientation.signs 10 0x75a6b2a68073a8b7a6b765b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_2_gram79_run0 : Option (Grid 12) := box30328_2_gram79_run0Rows.map Grid.ofRows
private theorem box30328_2_gram79_run0_eq : (box30328_2_gram37_right.bind (run row30328Orientation.signs 10 0x75a6b2a68073a8b7a6b765b765a7b3a787b5ba75)) = box30328_2_gram79_run0 := by decide +kernel

private theorem box30328_2_gram79_run : box30328_2_gram37_right.bind (run row30328Orientation.signs 10 0x75a6b2a68073a8b7a6b765b765a7b3a787b5ba75) = box30328_2_gram79_run0 :=
  box30328_2_gram79_run0_eq

private def box30328_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram79_run0 0 0 0 5 (62096059921958) false).map Grid.toRows)
private def box30328_2_gram79_left : Option (Grid 12) := box30328_2_gram79_leftRows.map Grid.ofRows
private theorem box30328_2_gram79_left_eq : splitChild? row30328Orientation.signs box30328_2_gram79_run0 0 0 0 5 (62096059921958) false = box30328_2_gram79_left := by decide +kernel

private def box30328_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram79_run0 0 0 0 5 (62096059921958) true).map Grid.toRows)
private def box30328_2_gram79_right : Option (Grid 12) := box30328_2_gram79_rightRows.map Grid.ofRows
private theorem box30328_2_gram79_right_eq : splitChild? row30328Orientation.signs box30328_2_gram79_run0 0 0 0 5 (62096059921958) true = box30328_2_gram79_right := by decide +kernel

private def box30328_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram79_left.bind (run row30328Orientation.signs 16 0x75305320321053b7b3a731808150a3203210a0b5b08370838073502187502150))).map Grid.toRows)
private def box30328_2_gram80_run0 : Option (Grid 12) := box30328_2_gram80_run0Rows.map Grid.ofRows
private theorem box30328_2_gram80_run0_eq : (box30328_2_gram79_left.bind (run row30328Orientation.signs 16 0x75305320321053b7b3a731808150a3203210a0b5b08370838073502187502150)) = box30328_2_gram80_run0 := by decide +kernel

private theorem box30328_2_gram80_run : box30328_2_gram79_left.bind (run row30328Orientation.signs 16 0x75305320321053b7b3a731808150a3203210a0b5b08370838073502187502150) = box30328_2_gram80_run0 :=
  box30328_2_gram80_run0_eq

def box30328_2_gram80 : Tree 12 := .close 16 0x75305320321053b7b3a731808150a3203210a0b5b08370838073502187502150
private theorem box30328_2_gram80_checked : box30328_2_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram80_run (by decide +kernel)

private def box30328_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram79_right.bind (run row30328Orientation.signs 6 0x31203210a062b05260522150))).map Grid.toRows)
private def box30328_2_gram81_run0 : Option (Grid 12) := box30328_2_gram81_run0Rows.map Grid.ofRows
private theorem box30328_2_gram81_run0_eq : (box30328_2_gram79_right.bind (run row30328Orientation.signs 6 0x31203210a062b05260522150)) = box30328_2_gram81_run0 := by decide +kernel

private theorem box30328_2_gram81_run : box30328_2_gram79_right.bind (run row30328Orientation.signs 6 0x31203210a062b05260522150) = box30328_2_gram81_run0 :=
  box30328_2_gram81_run0_eq

private def box30328_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram81_run0 0 0 0 7 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram81_left : Option (Grid 12) := box30328_2_gram81_leftRows.map Grid.ofRows
private theorem box30328_2_gram81_left_eq : splitChild? row30328Orientation.signs box30328_2_gram81_run0 0 0 0 7 (156926711306594) false = box30328_2_gram81_left := by decide +kernel

private def box30328_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram81_run0 0 0 0 7 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram81_right : Option (Grid 12) := box30328_2_gram81_rightRows.map Grid.ofRows
private theorem box30328_2_gram81_right_eq : splitChild? row30328Orientation.signs box30328_2_gram81_run0 0 0 0 7 (156926711306594) true = box30328_2_gram81_right := by decide +kernel

private def box30328_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram81_left.bind (run row30328Orientation.signs 28 0x6532658063805380865085206520632053108210321060b8b0a782b6a0858073b0523180875086508150b210a8b7b0a7a085a87580738750))).map Grid.toRows)
private def box30328_2_gram82_run0 : Option (Grid 12) := box30328_2_gram82_run0Rows.map Grid.ofRows
private theorem box30328_2_gram82_run0_eq : (box30328_2_gram81_left.bind (run row30328Orientation.signs 28 0x6532658063805380865085206520632053108210321060b8b0a782b6a0858073b0523180875086508150b210a8b7b0a7a085a87580738750)) = box30328_2_gram82_run0 := by decide +kernel

private theorem box30328_2_gram82_run : box30328_2_gram81_left.bind (run row30328Orientation.signs 28 0x6532658063805380865085206520632053108210321060b8b0a782b6a0858073b0523180875086508150b210a8b7b0a7a085a87580738750) = box30328_2_gram82_run0 :=
  box30328_2_gram82_run0_eq

def box30328_2_gram82 : Tree 12 := .close 28 0x6532658063805380865085206520632053108210321060b8b0a782b6a0858073b0523180875086508150b210a8b7b0a7a085a87580738750
private theorem box30328_2_gram82_checked : box30328_2_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram82_run (by decide +kernel)

private def box30328_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram81_right.bind (run row30328Orientation.signs 3 0x72a6a0737230))).map Grid.toRows)
private def box30328_2_gram83_run0 : Option (Grid 12) := box30328_2_gram83_run0Rows.map Grid.ofRows
private theorem box30328_2_gram83_run0_eq : (box30328_2_gram81_right.bind (run row30328Orientation.signs 3 0x72a6a0737230)) = box30328_2_gram83_run0 := by decide +kernel

private theorem box30328_2_gram83_run : box30328_2_gram81_right.bind (run row30328Orientation.signs 3 0x72a6a0737230) = box30328_2_gram83_run0 :=
  box30328_2_gram83_run0_eq

private def box30328_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram83_run0 0 0 5 7 (-69973799230109) false).map Grid.toRows)
private def box30328_2_gram83_left : Option (Grid 12) := box30328_2_gram83_leftRows.map Grid.ofRows
private theorem box30328_2_gram83_left_eq : splitChild? row30328Orientation.signs box30328_2_gram83_run0 0 0 5 7 (-69973799230109) false = box30328_2_gram83_left := by decide +kernel

private def box30328_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram83_run0 0 0 5 7 (-69973799230109) true).map Grid.toRows)
private def box30328_2_gram83_right : Option (Grid 12) := box30328_2_gram83_rightRows.map Grid.ofRows
private theorem box30328_2_gram83_right_eq : splitChild? row30328Orientation.signs box30328_2_gram83_run0 0 0 5 7 (-69973799230109) true = box30328_2_gram83_right := by decide +kernel

private def box30328_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram83_left.bind (run row30328Orientation.signs 12 0x8073873053a78073a372873072a687b5ba758073a6723270))).map Grid.toRows)
private def box30328_2_gram84_run0 : Option (Grid 12) := box30328_2_gram84_run0Rows.map Grid.ofRows
private theorem box30328_2_gram84_run0_eq : (box30328_2_gram83_left.bind (run row30328Orientation.signs 12 0x8073873053a78073a372873072a687b5ba758073a6723270)) = box30328_2_gram84_run0 := by decide +kernel

private theorem box30328_2_gram84_run : box30328_2_gram83_left.bind (run row30328Orientation.signs 12 0x8073873053a78073a372873072a687b5ba758073a6723270) = box30328_2_gram84_run0 :=
  box30328_2_gram84_run0_eq

private def box30328_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram84_run0 0 0 0 5 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram84_left : Option (Grid 12) := box30328_2_gram84_leftRows.map Grid.ofRows
private theorem box30328_2_gram84_left_eq : splitChild? row30328Orientation.signs box30328_2_gram84_run0 0 0 0 5 (85803722768117) false = box30328_2_gram84_left := by decide +kernel

private def box30328_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram84_run0 0 0 0 5 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram84_right : Option (Grid 12) := box30328_2_gram84_rightRows.map Grid.ofRows
private theorem box30328_2_gram84_right_eq : splitChild? row30328Orientation.signs box30328_2_gram84_run0 0 0 0 5 (85803722768117) true = box30328_2_gram84_right := by decide +kernel

private def box30328_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram84_left.bind (run row30328Orientation.signs 9 0xb3a7b3878753a32053203210318081502150))).map Grid.toRows)
private def box30328_2_gram85_run0 : Option (Grid 12) := box30328_2_gram85_run0Rows.map Grid.ofRows
private theorem box30328_2_gram85_run0_eq : (box30328_2_gram84_left.bind (run row30328Orientation.signs 9 0xb3a7b3878753a32053203210318081502150)) = box30328_2_gram85_run0 := by decide +kernel

private theorem box30328_2_gram85_run : box30328_2_gram84_left.bind (run row30328Orientation.signs 9 0xb3a7b3878753a32053203210318081502150) = box30328_2_gram85_run0 :=
  box30328_2_gram85_run0_eq

def box30328_2_gram85 : Tree 12 := .close 9 0xb3a7b3878753a32053203210318081502150
private theorem box30328_2_gram85_checked : box30328_2_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram85_run (by decide +kernel)

private def box30328_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram84_right.bind (run row30328Orientation.signs 6 0xa273a3203210318081502150))).map Grid.toRows)
private def box30328_2_gram86_run0 : Option (Grid 12) := box30328_2_gram86_run0Rows.map Grid.ofRows
private theorem box30328_2_gram86_run0_eq : (box30328_2_gram84_right.bind (run row30328Orientation.signs 6 0xa273a3203210318081502150)) = box30328_2_gram86_run0 := by decide +kernel

private theorem box30328_2_gram86_run : box30328_2_gram84_right.bind (run row30328Orientation.signs 6 0xa273a3203210318081502150) = box30328_2_gram86_run0 :=
  box30328_2_gram86_run0_eq

def box30328_2_gram86 : Tree 12 := .close 6 0xa273a3203210318081502150
private theorem box30328_2_gram86_checked : box30328_2_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram86_run (by decide +kernel)

def box30328_2_gram84 : Tree 12 := .split 12 0x8073873053a78073a372873072a687b5ba758073a6723270 0 5 (85803722768117) box30328_2_gram85 box30328_2_gram86
private theorem box30328_2_gram84_checked : box30328_2_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram83_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram84_run box30328_2_gram84_left_eq box30328_2_gram84_right_eq box30328_2_gram85_checked box30328_2_gram86_checked

private def box30328_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram83_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_2_gram87_run0 : Option (Grid 12) := box30328_2_gram87_run0Rows.map Grid.ofRows
private theorem box30328_2_gram87_run0_eq : (box30328_2_gram83_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_2_gram87_run0 := by decide +kernel

private theorem box30328_2_gram87_run : box30328_2_gram83_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_2_gram87_run0 :=
  box30328_2_gram87_run0_eq

def box30328_2_gram87 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_2_gram87_checked : box30328_2_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram87_run (by decide +kernel)

def box30328_2_gram83 : Tree 12 := .split 3 0x72a6a0737230 5 7 (-69973799230109) box30328_2_gram84 box30328_2_gram87
private theorem box30328_2_gram83_checked : box30328_2_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram83_run box30328_2_gram83_left_eq box30328_2_gram83_right_eq box30328_2_gram84_checked box30328_2_gram87_checked

def box30328_2_gram81 : Tree 12 := .split 6 0x31203210a062b05260522150 0 7 (156926711306594) box30328_2_gram82 box30328_2_gram83
private theorem box30328_2_gram81_checked : box30328_2_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram81_run box30328_2_gram81_left_eq box30328_2_gram81_right_eq box30328_2_gram82_checked box30328_2_gram83_checked

def box30328_2_gram79 : Tree 12 := .split 10 0x75a6b2a68073a8b7a6b765b765a7b3a787b5ba75 0 5 (62096059921958) box30328_2_gram80 box30328_2_gram81
private theorem box30328_2_gram79_checked : box30328_2_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram79_run box30328_2_gram79_left_eq box30328_2_gram79_right_eq box30328_2_gram80_checked box30328_2_gram81_checked

def box30328_2_gram37 : Tree 12 := .split 2 0xa0737230 5 7 (-112251191496289) box30328_2_gram38 box30328_2_gram79
theorem box30328_2_gram37_checked : box30328_2_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram37_run box30328_2_gram37_left_eq box30328_2_gram37_right_eq box30328_2_gram38_checked box30328_2_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

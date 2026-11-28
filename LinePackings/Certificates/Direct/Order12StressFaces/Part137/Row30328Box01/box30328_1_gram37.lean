module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_1_gram37_run0 : Option (Grid 12) := box30328_1_gram37_run0Rows.map Grid.ofRows
private theorem box30328_1_gram37_run0_eq : (box30328_1_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_1_gram37_run0 := by decide +kernel

private theorem box30328_1_gram37_run : box30328_1_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_1_gram37_run0 :=
  box30328_1_gram37_run0_eq

private def box30328_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram37_run0 0 0 5 7 (-111712545822455) false).map Grid.toRows)
private def box30328_1_gram37_left : Option (Grid 12) := box30328_1_gram37_leftRows.map Grid.ofRows
private theorem box30328_1_gram37_left_eq : splitChild? row30328Orientation.signs box30328_1_gram37_run0 0 0 5 7 (-111712545822455) false = box30328_1_gram37_left := by decide +kernel

private def box30328_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram37_run0 0 0 5 7 (-111712545822455) true).map Grid.toRows)
private def box30328_1_gram37_right : Option (Grid 12) := box30328_1_gram37_rightRows.map Grid.ofRows
private theorem box30328_1_gram37_right_eq : splitChild? row30328Orientation.signs box30328_1_gram37_run0 0 0 5 7 (-111712545822455) true = box30328_1_gram37_right := by decide +kernel

private def box30328_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram37_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_1_gram38_run0 : Option (Grid 12) := box30328_1_gram38_run0Rows.map Grid.ofRows
private theorem box30328_1_gram38_run0_eq : (box30328_1_gram37_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_1_gram38_run0 := by decide +kernel

private theorem box30328_1_gram38_run : box30328_1_gram37_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_1_gram38_run0 :=
  box30328_1_gram38_run0_eq

private def box30328_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram38_run0 0 0 0 5 (61648127543458) false).map Grid.toRows)
private def box30328_1_gram38_left : Option (Grid 12) := box30328_1_gram38_leftRows.map Grid.ofRows
private theorem box30328_1_gram38_left_eq : splitChild? row30328Orientation.signs box30328_1_gram38_run0 0 0 0 5 (61648127543458) false = box30328_1_gram38_left := by decide +kernel

private def box30328_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram38_run0 0 0 0 5 (61648127543458) true).map Grid.toRows)
private def box30328_1_gram38_right : Option (Grid 12) := box30328_1_gram38_rightRows.map Grid.ofRows
private theorem box30328_1_gram38_right_eq : splitChild? row30328Orientation.signs box30328_1_gram38_run0 0 0 0 5 (61648127543458) true = box30328_1_gram38_right := by decide +kernel

private def box30328_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram38_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_1_gram39_run0 : Option (Grid 12) := box30328_1_gram39_run0Rows.map Grid.ofRows
private theorem box30328_1_gram39_run0_eq : (box30328_1_gram38_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_1_gram39_run0 := by decide +kernel

private theorem box30328_1_gram39_run : box30328_1_gram38_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_1_gram39_run0 :=
  box30328_1_gram39_run0_eq

private def box30328_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram39_run0 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram39_left : Option (Grid 12) := box30328_1_gram39_leftRows.map Grid.ofRows
private theorem box30328_1_gram39_left_eq : splitChild? row30328Orientation.signs box30328_1_gram39_run0 0 0 0 7 (156654255211450) false = box30328_1_gram39_left := by decide +kernel

private def box30328_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram39_run0 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram39_right : Option (Grid 12) := box30328_1_gram39_rightRows.map Grid.ofRows
private theorem box30328_1_gram39_right_eq : splitChild? row30328Orientation.signs box30328_1_gram39_run0 0 0 0 7 (156654255211450) true = box30328_1_gram39_right := by decide +kernel

private def box30328_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052))).map Grid.toRows)
private def box30328_1_gram40_run0 : Option (Grid 12) := box30328_1_gram40_run0Rows.map Grid.ofRows
private theorem box30328_1_gram40_run0_eq : (box30328_1_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052)) = box30328_1_gram40_run0 := by decide +kernel

private theorem box30328_1_gram40_run : box30328_1_gram39_left.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052) = box30328_1_gram40_run0 :=
  box30328_1_gram40_run0_eq

private def box30328_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram40_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram40_left : Option (Grid 12) := box30328_1_gram40_leftRows.map Grid.ofRows
private theorem box30328_1_gram40_left_eq : splitChild? row30328Orientation.signs box30328_1_gram40_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram40_left := by decide +kernel

private def box30328_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram40_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram40_right : Option (Grid 12) := box30328_1_gram40_rightRows.map Grid.ofRows
private theorem box30328_1_gram40_right_eq : splitChild? row30328Orientation.signs box30328_1_gram40_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram40_right := by decide +kernel

private def box30328_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram40_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_1_gram41_run0 : Option (Grid 12) := box30328_1_gram41_run0Rows.map Grid.ofRows
private theorem box30328_1_gram41_run0_eq : (box30328_1_gram40_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_1_gram41_run0 := by decide +kernel

private theorem box30328_1_gram41_run : box30328_1_gram40_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_1_gram41_run0 :=
  box30328_1_gram41_run0_eq

private def box30328_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram41_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram41_left : Option (Grid 12) := box30328_1_gram41_leftRows.map Grid.ofRows
private theorem box30328_1_gram41_left_eq : splitChild? row30328Orientation.signs box30328_1_gram41_run0 0 0 0 7 (132902723294452) false = box30328_1_gram41_left := by decide +kernel

private def box30328_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram41_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram41_right : Option (Grid 12) := box30328_1_gram41_rightRows.map Grid.ofRows
private theorem box30328_1_gram41_right_eq : splitChild? row30328Orientation.signs box30328_1_gram41_run0 0 0 0 7 (132902723294452) true = box30328_1_gram41_right := by decide +kernel

private def box30328_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram41_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5b3a0a12071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_1_gram42_run0 : Option (Grid 12) := box30328_1_gram42_run0Rows.map Grid.ofRows
private theorem box30328_1_gram42_run0_eq : (box30328_1_gram41_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5b3a0a12071203120b073b3a2a372a07232707250)) = box30328_1_gram42_run0 := by decide +kernel

private theorem box30328_1_gram42_run : box30328_1_gram41_left.bind (run row30328Orientation.signs 15 0x5320321053b731b771a5b3a0a12071203120b073b3a2a372a07232707250) = box30328_1_gram42_run0 :=
  box30328_1_gram42_run0_eq

def box30328_1_gram42 : Tree 12 := .close 15 0x5320321053b731b771a5b3a0a12071203120b073b3a2a372a07232707250
private theorem box30328_1_gram42_checked : box30328_1_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram42_run (by decide +kernel)

private def box30328_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_1_gram43_run0 : Option (Grid 12) := box30328_1_gram43_run0Rows.map Grid.ofRows
private theorem box30328_1_gram43_run0_eq : (box30328_1_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230)) = box30328_1_gram43_run0 := by decide +kernel

private theorem box30328_1_gram43_run : box30328_1_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230) = box30328_1_gram43_run0 :=
  box30328_1_gram43_run0_eq

def box30328_1_gram43 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230
private theorem box30328_1_gram43_checked : box30328_1_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram43_run (by decide +kernel)

def box30328_1_gram41 : Tree 12 := .split 1 0xba75 0 7 (132902723294452) box30328_1_gram42 box30328_1_gram43
private theorem box30328_1_gram41_checked : box30328_1_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram41_run box30328_1_gram41_left_eq box30328_1_gram41_right_eq box30328_1_gram42_checked box30328_1_gram43_checked

private theorem box30328_1_gram44_run : box30328_1_gram40_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram40_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram40_right

private def box30328_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram40_right 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram44_left : Option (Grid 12) := box30328_1_gram44_leftRows.map Grid.ofRows
private theorem box30328_1_gram44_left_eq : splitChild? row30328Orientation.signs box30328_1_gram40_right 0 0 0 7 (132902723294452) false = box30328_1_gram44_left := by decide +kernel

private def box30328_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram40_right 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram44_right : Option (Grid 12) := box30328_1_gram44_rightRows.map Grid.ofRows
private theorem box30328_1_gram44_right_eq : splitChild? row30328Orientation.signs box30328_1_gram40_right 0 0 0 7 (132902723294452) true = box30328_1_gram44_right := by decide +kernel

private def box30328_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_1_gram45_run0 : Option (Grid 12) := box30328_1_gram45_run0Rows.map Grid.ofRows
private theorem box30328_1_gram45_run0_eq : (box30328_1_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_1_gram45_run0 := by decide +kernel

private theorem box30328_1_gram45_run : box30328_1_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_1_gram45_run0 :=
  box30328_1_gram45_run0_eq

def box30328_1_gram45 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_1_gram45_checked : box30328_1_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram45_run (by decide +kernel)

private def box30328_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230))).map Grid.toRows)
private def box30328_1_gram46_run0 : Option (Grid 12) := box30328_1_gram46_run0Rows.map Grid.ofRows
private theorem box30328_1_gram46_run0_eq : (box30328_1_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230)) = box30328_1_gram46_run0 := by decide +kernel

private theorem box30328_1_gram46_run : box30328_1_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230) = box30328_1_gram46_run0 :=
  box30328_1_gram46_run0_eq

def box30328_1_gram46 : Tree 12 := .close 7 0x70a5a075a072a052a27072507230
private theorem box30328_1_gram46_checked : box30328_1_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram46_run (by decide +kernel)

def box30328_1_gram44 : Tree 12 := .split 0 0x0 0 7 (132902723294452) box30328_1_gram45 box30328_1_gram46
private theorem box30328_1_gram44_checked : box30328_1_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram44_run box30328_1_gram44_left_eq box30328_1_gram44_right_eq box30328_1_gram45_checked box30328_1_gram46_checked

def box30328_1_gram40 : Tree 12 := .split 9 0x50212150502121505021215050212150a052 5 7 (-157934932433951) box30328_1_gram41 box30328_1_gram44
private theorem box30328_1_gram40_checked : box30328_1_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram40_run box30328_1_gram40_left_eq box30328_1_gram40_right_eq box30328_1_gram41_checked box30328_1_gram44_checked

private def box30328_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram39_right.bind (run row30328Orientation.signs 11 0xa073a372502132707250215050212150502121507230))).map Grid.toRows)
private def box30328_1_gram47_run0 : Option (Grid 12) := box30328_1_gram47_run0Rows.map Grid.ofRows
private theorem box30328_1_gram47_run0_eq : (box30328_1_gram39_right.bind (run row30328Orientation.signs 11 0xa073a372502132707250215050212150502121507230)) = box30328_1_gram47_run0 := by decide +kernel

private theorem box30328_1_gram47_run : box30328_1_gram39_right.bind (run row30328Orientation.signs 11 0xa073a372502132707250215050212150502121507230) = box30328_1_gram47_run0 :=
  box30328_1_gram47_run0_eq

private def box30328_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram47_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram47_left : Option (Grid 12) := box30328_1_gram47_leftRows.map Grid.ofRows
private theorem box30328_1_gram47_left_eq : splitChild? row30328Orientation.signs box30328_1_gram47_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram47_left := by decide +kernel

private def box30328_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram47_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram47_right : Option (Grid 12) := box30328_1_gram47_rightRows.map Grid.ofRows
private theorem box30328_1_gram47_right_eq : splitChild? row30328Orientation.signs box30328_1_gram47_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram47_right := by decide +kernel

private def box30328_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram47_left.bind (run row30328Orientation.signs 5 0x723032a772a5a3727250))).map Grid.toRows)
private def box30328_1_gram48_run0 : Option (Grid 12) := box30328_1_gram48_run0Rows.map Grid.ofRows
private theorem box30328_1_gram48_run0_eq : (box30328_1_gram47_left.bind (run row30328Orientation.signs 5 0x723032a772a5a3727250)) = box30328_1_gram48_run0 := by decide +kernel

private theorem box30328_1_gram48_run : box30328_1_gram47_left.bind (run row30328Orientation.signs 5 0x723032a772a5a3727250) = box30328_1_gram48_run0 :=
  box30328_1_gram48_run0_eq

def box30328_1_gram48 : Tree 12 := .close 5 0x723032a772a5a3727250
private theorem box30328_1_gram48_checked : box30328_1_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram48_run (by decide +kernel)

private theorem box30328_1_gram49_run : box30328_1_gram47_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram47_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram47_right

private def box30328_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram47_right 0 0 0 7 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram49_left : Option (Grid 12) := box30328_1_gram49_leftRows.map Grid.ofRows
private theorem box30328_1_gram49_left_eq : splitChild? row30328Orientation.signs box30328_1_gram47_right 0 0 0 7 (180405787128448) false = box30328_1_gram49_left := by decide +kernel

private def box30328_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram47_right 0 0 0 7 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram49_right : Option (Grid 12) := box30328_1_gram49_rightRows.map Grid.ofRows
private theorem box30328_1_gram49_right_eq : splitChild? row30328Orientation.signs box30328_1_gram47_right 0 0 0 7 (180405787128448) true = box30328_1_gram49_right := by decide +kernel

private def box30328_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250))).map Grid.toRows)
private def box30328_1_gram50_run0 : Option (Grid 12) := box30328_1_gram50_run0Rows.map Grid.ofRows
private theorem box30328_1_gram50_run0_eq : (box30328_1_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250)) = box30328_1_gram50_run0 := by decide +kernel

private theorem box30328_1_gram50_run : box30328_1_gram49_left.bind (run row30328Orientation.signs 9 0x73507530532053a732a7a372a27032707250) = box30328_1_gram50_run0 :=
  box30328_1_gram50_run0_eq

def box30328_1_gram50 : Tree 12 := .close 9 0x73507530532053a732a7a372a27032707250
private theorem box30328_1_gram50_checked : box30328_1_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram50_run (by decide +kernel)

private def box30328_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_1_gram51_run0 : Option (Grid 12) := box30328_1_gram51_run0Rows.map Grid.ofRows
private theorem box30328_1_gram51_run0_eq : (box30328_1_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_1_gram51_run0 := by decide +kernel

private theorem box30328_1_gram51_run : box30328_1_gram49_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_1_gram51_run0 :=
  box30328_1_gram51_run0_eq

def box30328_1_gram51 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_1_gram51_checked : box30328_1_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram51_run (by decide +kernel)

def box30328_1_gram49 : Tree 12 := .split 0 0x0 0 7 (180405787128448) box30328_1_gram50 box30328_1_gram51
private theorem box30328_1_gram49_checked : box30328_1_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram49_run box30328_1_gram49_left_eq box30328_1_gram49_right_eq box30328_1_gram50_checked box30328_1_gram51_checked

def box30328_1_gram47 : Tree 12 := .split 11 0xa073a372502132707250215050212150502121507230 5 7 (-157934932433951) box30328_1_gram48 box30328_1_gram49
private theorem box30328_1_gram47_checked : box30328_1_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram47_run box30328_1_gram47_left_eq box30328_1_gram47_right_eq box30328_1_gram48_checked box30328_1_gram49_checked

def box30328_1_gram39 : Tree 12 := .split 1 0xb051 0 7 (156654255211450) box30328_1_gram40 box30328_1_gram47
private theorem box30328_1_gram39_checked : box30328_1_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram39_run box30328_1_gram39_left_eq box30328_1_gram39_right_eq box30328_1_gram40_checked box30328_1_gram47_checked

private theorem box30328_1_gram52_run : box30328_1_gram38_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram38_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram38_right

private def box30328_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram38_right 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram52_left : Option (Grid 12) := box30328_1_gram52_leftRows.map Grid.ofRows
private theorem box30328_1_gram52_left_eq : splitChild? row30328Orientation.signs box30328_1_gram38_right 0 0 0 7 (156654255211450) false = box30328_1_gram52_left := by decide +kernel

private def box30328_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram38_right 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram52_right : Option (Grid 12) := box30328_1_gram52_rightRows.map Grid.ofRows
private theorem box30328_1_gram52_right_eq : splitChild? row30328Orientation.signs box30328_1_gram38_right 0 0 0 7 (156654255211450) true = box30328_1_gram52_right := by decide +kernel

private def box30328_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_1_gram53_run0 : Option (Grid 12) := box30328_1_gram53_run0Rows.map Grid.ofRows
private theorem box30328_1_gram53_run0_eq : (box30328_1_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_1_gram53_run0 := by decide +kernel

private theorem box30328_1_gram53_run : box30328_1_gram52_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_1_gram53_run0 :=
  box30328_1_gram53_run0_eq

private def box30328_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram53_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram53_left : Option (Grid 12) := box30328_1_gram53_leftRows.map Grid.ofRows
private theorem box30328_1_gram53_left_eq : splitChild? row30328Orientation.signs box30328_1_gram53_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram53_left := by decide +kernel

private def box30328_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram53_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram53_right : Option (Grid 12) := box30328_1_gram53_rightRows.map Grid.ofRows
private theorem box30328_1_gram53_right_eq : splitChild? row30328Orientation.signs box30328_1_gram53_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram53_right := by decide +kernel

private def box30328_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram53_left.bind (run row30328Orientation.signs 4 0xb2a572a5ba753270))).map Grid.toRows)
private def box30328_1_gram54_run0 : Option (Grid 12) := box30328_1_gram54_run0Rows.map Grid.ofRows
private theorem box30328_1_gram54_run0_eq : (box30328_1_gram53_left.bind (run row30328Orientation.signs 4 0xb2a572a5ba753270)) = box30328_1_gram54_run0 := by decide +kernel

private theorem box30328_1_gram54_run : box30328_1_gram53_left.bind (run row30328Orientation.signs 4 0xb2a572a5ba753270) = box30328_1_gram54_run0 :=
  box30328_1_gram54_run0_eq

private def box30328_1_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram54_run0 0 0 0 5 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram54_left : Option (Grid 12) := box30328_1_gram54_leftRows.map Grid.ofRows
private theorem box30328_1_gram54_left_eq : splitChild? row30328Orientation.signs box30328_1_gram54_run0 0 0 0 5 (85399659460456) false = box30328_1_gram54_left := by decide +kernel

private def box30328_1_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram54_run0 0 0 0 5 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram54_right : Option (Grid 12) := box30328_1_gram54_rightRows.map Grid.ofRows
private theorem box30328_1_gram54_right_eq : splitChild? row30328Orientation.signs box30328_1_gram54_run0 0 0 0 5 (85399659460456) true = box30328_1_gram54_right := by decide +kernel

private def box30328_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_1_gram55_run0 : Option (Grid 12) := box30328_1_gram55_run0Rows.map Grid.ofRows
private theorem box30328_1_gram55_run0_eq : (box30328_1_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_1_gram55_run0 := by decide +kernel

private theorem box30328_1_gram55_run : box30328_1_gram54_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_1_gram55_run0 :=
  box30328_1_gram55_run0_eq

private def box30328_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram55_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram55_left : Option (Grid 12) := box30328_1_gram55_leftRows.map Grid.ofRows
private theorem box30328_1_gram55_left_eq : splitChild? row30328Orientation.signs box30328_1_gram55_run0 0 0 0 7 (132902723294452) false = box30328_1_gram55_left := by decide +kernel

private def box30328_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram55_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram55_right : Option (Grid 12) := box30328_1_gram55_rightRows.map Grid.ofRows
private theorem box30328_1_gram55_right_eq : splitChild? row30328Orientation.signs box30328_1_gram55_run0 0 0 0 7 (132902723294452) true = box30328_1_gram55_right := by decide +kernel

private def box30328_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram55_left.bind (run row30328Orientation.signs 32 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072b052a05172a06370a120b210b376b073a0726072a05172a06370a120b376a0726072a05172a06370a120a072607272a06372a0723270))).map Grid.toRows)
private def box30328_1_gram56_run0 : Option (Grid 12) := box30328_1_gram56_run0Rows.map Grid.ofRows
private theorem box30328_1_gram56_run0_eq : (box30328_1_gram55_left.bind (run row30328Orientation.signs 32 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072b052a05172a06370a120b210b376b073a0726072a05172a06370a120b376a0726072a05172a06370a120a072607272a06372a0723270)) = box30328_1_gram56_run0 := by decide +kernel

private def box30328_1_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram56_run0.bind (run row30328Orientation.signs 32 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270))).map Grid.toRows)
private def box30328_1_gram56_run32 : Option (Grid 12) := box30328_1_gram56_run32Rows.map Grid.ofRows
private theorem box30328_1_gram56_run32_eq : (box30328_1_gram56_run0.bind (run row30328Orientation.signs 32 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270)) = box30328_1_gram56_run32 := by decide +kernel

private def box30328_1_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram56_run32.bind (run row30328Orientation.signs 28 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a0))).map Grid.toRows)
private def box30328_1_gram56_run64 : Option (Grid 12) := box30328_1_gram56_run64Rows.map Grid.ofRows
private theorem box30328_1_gram56_run64_eq : (box30328_1_gram56_run32.bind (run row30328Orientation.signs 28 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a0)) = box30328_1_gram56_run64 := by decide +kernel

private theorem box30328_1_gram56_run : box30328_1_gram55_left.bind (run row30328Orientation.signs 92 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072b052a05172a06370a120b210b376b073a0726072a05172a06370a120b376a0726072a05172a06370a120a072607272a06372a0723270) = box30328_1_gram56_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072b052a05172a06370a120b210b376b073a0726072a05172a06370a120b376a0726072a05172a06370a120a072607272a06372a0723270 box30328_1_gram56_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270 box30328_1_gram56_run32_eq (box30328_1_gram56_run64_eq))

def box30328_1_gram56 : Tree 12 := .close 92 0x5031315053203120321053b7327672b531a5638565838653a372637265b0b350b2505320b210321063b853b731b771a5b0736072a1b0b3a072a0ba508650b073a372a072b052a051b3a072a032a0a12071203120b210b073a372a072b052a051b3a072a03270a120b210b073a372a072b052a05172a03270a120b210b376b073a072b052a05172a06370a120b210b376b073a0726072a05172a06370a120b376a0726072a05172a06370a120a072607272a06372a0723270
private theorem box30328_1_gram56_checked : box30328_1_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram56_run (by decide +kernel)

private def box30328_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram55_right.bind (run row30328Orientation.signs 32 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b771a5b07360736072b052b3a072a0a1207120b21063b8b073a372a072b052b3a072a086503120b210b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_1_gram57_run0 : Option (Grid 12) := box30328_1_gram57_run0Rows.map Grid.ofRows
private theorem box30328_1_gram57_run0_eq : (box30328_1_gram55_right.bind (run row30328Orientation.signs 32 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b771a5b07360736072b052b3a072a0a1207120b21063b8b073a372a072b052b3a072a086503120b210b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_1_gram57_run0 := by decide +kernel

private def box30328_1_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram57_run0.bind (run row30328Orientation.signs 18 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b7))).map Grid.toRows)
private def box30328_1_gram57_run32 : Option (Grid 12) := box30328_1_gram57_run32Rows.map Grid.ofRows
private theorem box30328_1_gram57_run32_eq : (box30328_1_gram57_run0.bind (run row30328Orientation.signs 18 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b7)) = box30328_1_gram57_run32 := by decide +kernel

private theorem box30328_1_gram57_run : box30328_1_gram55_right.bind (run row30328Orientation.signs 50 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b771a5b07360736072b052b3a072a0a1207120b21063b8b073a372a072b052b3a072a086503120b210b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_1_gram57_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b771a5b07360736072b052b3a072a0a1207120b21063b8b073a372a072b052b3a072a086503120b210b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_1_gram57_run0_eq (box30328_1_gram57_run32_eq)

def box30328_1_gram57 : Tree 12 := .close 50 0x508660b56583b0737063865380536372607265b0b3a0726076205320321063b853b731b771a5b07360736072b052b3a072a0a1207120b21063b8b073a372a072b052b3a072a086503120b210b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_1_gram57_checked : box30328_1_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram57_run (by decide +kernel)

def box30328_1_gram55 : Tree 12 := .split 2 0xb0522150 0 7 (132902723294452) box30328_1_gram56 box30328_1_gram57
private theorem box30328_1_gram55_checked : box30328_1_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram55_run box30328_1_gram55_left_eq box30328_1_gram55_right_eq box30328_1_gram56_checked box30328_1_gram57_checked

private def box30328_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_1_gram58_run0 : Option (Grid 12) := box30328_1_gram58_run0Rows.map Grid.ofRows
private theorem box30328_1_gram58_run0_eq : (box30328_1_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_1_gram58_run0 := by decide +kernel

private theorem box30328_1_gram58_run : box30328_1_gram54_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_1_gram58_run0 :=
  box30328_1_gram58_run0_eq

private def box30328_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram58_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram58_left : Option (Grid 12) := box30328_1_gram58_leftRows.map Grid.ofRows
private theorem box30328_1_gram58_left_eq : splitChild? row30328Orientation.signs box30328_1_gram58_run0 0 0 0 7 (132902723294452) false = box30328_1_gram58_left := by decide +kernel

private def box30328_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram58_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram58_right : Option (Grid 12) := box30328_1_gram58_rightRows.map Grid.ofRows
private theorem box30328_1_gram58_right_eq : splitChild? row30328Orientation.signs box30328_1_gram58_run0 0 0 0 7 (132902723294452) true = box30328_1_gram58_right := by decide +kernel

private def box30328_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram58_left.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a05172a0a120b210b376b073a072a05172a06370a120b376a0726072a05172a06370a1206372a072607232707120))).map Grid.toRows)
private def box30328_1_gram59_run0 : Option (Grid 12) := box30328_1_gram59_run0Rows.map Grid.ofRows
private theorem box30328_1_gram59_run0_eq : (box30328_1_gram58_left.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a05172a0a120b210b376b073a072a05172a06370a120b376a0726072a05172a06370a1206372a072607232707120)) = box30328_1_gram59_run0 := by decide +kernel

private def box30328_1_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram59_run0.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051))).map Grid.toRows)
private def box30328_1_gram59_run32 : Option (Grid 12) := box30328_1_gram59_run32Rows.map Grid.ofRows
private theorem box30328_1_gram59_run32_eq : (box30328_1_gram59_run0.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051)) = box30328_1_gram59_run32 := by decide +kernel

private def box30328_1_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram59_run32.bind (run row30328Orientation.signs 11 0x76327230321063b8327672b531a5638565838653a372))).map Grid.toRows)
private def box30328_1_gram59_run64 : Option (Grid 12) := box30328_1_gram59_run64Rows.map Grid.ofRows
private theorem box30328_1_gram59_run64_eq : (box30328_1_gram59_run32.bind (run row30328Orientation.signs 11 0x76327230321063b8327672b531a5638565838653a372)) = box30328_1_gram59_run64 := by decide +kernel

private theorem box30328_1_gram59_run : box30328_1_gram58_left.bind (run row30328Orientation.signs 75 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a05172a0a120b210b376b073a072a05172a06370a120b376a0726072a05172a06370a1206372a072607232707120) = box30328_1_gram59_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a05172a0a120b210b376b073a072a05172a06370a120b376a0726072a05172a06370a1206372a072607232707120 box30328_1_gram59_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051 box30328_1_gram59_run32_eq (box30328_1_gram59_run64_eq))

def box30328_1_gram59 : Tree 12 := .close 75 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b771a5b073607272a0b3708650a120b31031b771a5b073a0726072b052a051b3a072a0a120b210b073a372a072b052a051b3a072a032a0a120b210b073a372a072b052a05172a0a120b210b376b073a072a05172a06370a120b376a0726072a05172a06370a1206372a072607232707120
private theorem box30328_1_gram59_checked : box30328_1_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram59_run (by decide +kernel)

private def box30328_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram58_right.bind (run row30328Orientation.signs 32 0x632032766385607386b063707260865076206520532063b853b760736072b052b3a072a032a08650b21063b8b0736572a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_1_gram60_run0 : Option (Grid 12) := box30328_1_gram60_run0Rows.map Grid.ofRows
private theorem box30328_1_gram60_run0_eq : (box30328_1_gram58_right.bind (run row30328Orientation.signs 32 0x632032766385607386b063707260865076206520532063b853b760736072b052b3a072a032a08650b21063b8b0736572a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_1_gram60_run0 := by decide +kernel

private def box30328_1_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram60_run0.bind (run row30328Orientation.signs 12 0x632032766385607386b063707260865076206520532063b8))).map Grid.toRows)
private def box30328_1_gram60_run32 : Option (Grid 12) := box30328_1_gram60_run32Rows.map Grid.ofRows
private theorem box30328_1_gram60_run32_eq : (box30328_1_gram60_run0.bind (run row30328Orientation.signs 12 0x632032766385607386b063707260865076206520532063b8)) = box30328_1_gram60_run32 := by decide +kernel

private theorem box30328_1_gram60_run : box30328_1_gram58_right.bind (run row30328Orientation.signs 44 0x632032766385607386b063707260865076206520532063b853b760736072b052b3a072a032a08650b21063b8b0736572a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_1_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x632032766385607386b063707260865076206520532063b853b760736072b052b3a072a032a08650b21063b8b0736572a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_1_gram60_run0_eq (box30328_1_gram60_run32_eq)

def box30328_1_gram60 : Tree 12 := .close 44 0x632032766385607386b063707260865076206520532063b853b760736072b052b3a072a032a08650b21063b8b0736572a372a0726072b052b3a072a08650b210b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_1_gram60_checked : box30328_1_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram60_run (by decide +kernel)

def box30328_1_gram58 : Tree 12 := .split 3 0x3120b0522150 0 7 (132902723294452) box30328_1_gram59 box30328_1_gram60
private theorem box30328_1_gram58_checked : box30328_1_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram54_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram58_run box30328_1_gram58_left_eq box30328_1_gram58_right_eq box30328_1_gram59_checked box30328_1_gram60_checked

def box30328_1_gram54 : Tree 12 := .split 4 0xb2a572a5ba753270 0 5 (85399659460456) box30328_1_gram55 box30328_1_gram58
private theorem box30328_1_gram54_checked : box30328_1_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram53_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram54_run box30328_1_gram54_left_eq box30328_1_gram54_right_eq box30328_1_gram55_checked box30328_1_gram58_checked

private def box30328_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_1_gram61_run0 : Option (Grid 12) := box30328_1_gram61_run0Rows.map Grid.ofRows
private theorem box30328_1_gram61_run0_eq : (box30328_1_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_1_gram61_run0 := by decide +kernel

private theorem box30328_1_gram61_run : box30328_1_gram53_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_1_gram61_run0 :=
  box30328_1_gram61_run0_eq

private def box30328_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram61_run0 0 0 0 5 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram61_left : Option (Grid 12) := box30328_1_gram61_leftRows.map Grid.ofRows
private theorem box30328_1_gram61_left_eq : splitChild? row30328Orientation.signs box30328_1_gram61_run0 0 0 0 5 (85399659460456) false = box30328_1_gram61_left := by decide +kernel

private def box30328_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram61_run0 0 0 0 5 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram61_right : Option (Grid 12) := box30328_1_gram61_rightRows.map Grid.ofRows
private theorem box30328_1_gram61_right_eq : splitChild? row30328Orientation.signs box30328_1_gram61_run0 0 0 0 5 (85399659460456) true = box30328_1_gram61_right := by decide +kernel

private def box30328_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_1_gram62_run0 : Option (Grid 12) := box30328_1_gram62_run0Rows.map Grid.ofRows
private theorem box30328_1_gram62_run0_eq : (box30328_1_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_1_gram62_run0 := by decide +kernel

private theorem box30328_1_gram62_run : box30328_1_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_1_gram62_run0 :=
  box30328_1_gram62_run0_eq

private def box30328_1_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram62_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram62_left : Option (Grid 12) := box30328_1_gram62_leftRows.map Grid.ofRows
private theorem box30328_1_gram62_left_eq : splitChild? row30328Orientation.signs box30328_1_gram62_run0 0 0 0 7 (132902723294452) false = box30328_1_gram62_left := by decide +kernel

private def box30328_1_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram62_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram62_right : Option (Grid 12) := box30328_1_gram62_rightRows.map Grid.ofRows
private theorem box30328_1_gram62_right_eq : splitChild? row30328Orientation.signs box30328_1_gram62_run0 0 0 0 7 (132902723294452) true = box30328_1_gram62_right := by decide +kernel

private def box30328_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram62_left.bind (run row30328Orientation.signs 30 0x75305320321031b753a7b3a5a372327053207120721071a572a03120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0))).map Grid.toRows)
private def box30328_1_gram63_run0 : Option (Grid 12) := box30328_1_gram63_run0Rows.map Grid.ofRows
private theorem box30328_1_gram63_run0_eq : (box30328_1_gram62_left.bind (run row30328Orientation.signs 30 0x75305320321031b753a7b3a5a372327053207120721071a572a03120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0)) = box30328_1_gram63_run0 := by decide +kernel

private theorem box30328_1_gram63_run : box30328_1_gram62_left.bind (run row30328Orientation.signs 30 0x75305320321031b753a7b3a5a372327053207120721071a572a03120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0) = box30328_1_gram63_run0 :=
  box30328_1_gram63_run0_eq

def box30328_1_gram63 : Tree 12 := .close 30 0x75305320321031b753a7b3a5a372327053207120721071a572a03120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07272a0a07272a0
private theorem box30328_1_gram63_checked : box30328_1_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram63_run (by decide +kernel)

private def box30328_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram62_right.bind (run row30328Orientation.signs 26 0x7053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a7a372a07272a032707120a07272a0a0737230))).map Grid.toRows)
private def box30328_1_gram64_run0 : Option (Grid 12) := box30328_1_gram64_run0Rows.map Grid.ofRows
private theorem box30328_1_gram64_run0_eq : (box30328_1_gram62_right.bind (run row30328Orientation.signs 26 0x7053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a7a372a07272a032707120a07272a0a0737230)) = box30328_1_gram64_run0 := by decide +kernel

private theorem box30328_1_gram64_run : box30328_1_gram62_right.bind (run row30328Orientation.signs 26 0x7053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a7a372a07272a032707120a07272a0a0737230) = box30328_1_gram64_run0 :=
  box30328_1_gram64_run0_eq

def box30328_1_gram64 : Tree 12 := .close 26 0x7053537075305320321053b731b7b3a571a5a37272a03270532071203120a1b753a7a372a07272a032707120a07272a0a0737230
private theorem box30328_1_gram64_checked : box30328_1_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram64_run (by decide +kernel)

def box30328_1_gram62 : Tree 12 := .split 2 0xa0b52150 0 7 (132902723294452) box30328_1_gram63 box30328_1_gram64
private theorem box30328_1_gram62_checked : box30328_1_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram62_run box30328_1_gram62_left_eq box30328_1_gram62_right_eq box30328_1_gram63_checked box30328_1_gram64_checked

private def box30328_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram61_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_1_gram65_run0 : Option (Grid 12) := box30328_1_gram65_run0Rows.map Grid.ofRows
private theorem box30328_1_gram65_run0_eq : (box30328_1_gram61_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_1_gram65_run0 := by decide +kernel

private theorem box30328_1_gram65_run : box30328_1_gram61_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_1_gram65_run0 :=
  box30328_1_gram65_run0_eq

private def box30328_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram65_run0 0 0 0 7 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram65_left : Option (Grid 12) := box30328_1_gram65_leftRows.map Grid.ofRows
private theorem box30328_1_gram65_left_eq : splitChild? row30328Orientation.signs box30328_1_gram65_run0 0 0 0 7 (132902723294452) false = box30328_1_gram65_left := by decide +kernel

private def box30328_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram65_run0 0 0 0 7 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram65_right : Option (Grid 12) := box30328_1_gram65_rightRows.map Grid.ofRows
private theorem box30328_1_gram65_right_eq : splitChild? row30328Orientation.signs box30328_1_gram65_run0 0 0 0 7 (132902723294452) true = box30328_1_gram65_right := by decide +kernel

private def box30328_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram65_left.bind (run row30328Orientation.signs 27 0x7053537075305320321053b731b7b3a5a3725320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_1_gram66_run0 : Option (Grid 12) := box30328_1_gram66_run0Rows.map Grid.ofRows
private theorem box30328_1_gram66_run0_eq : (box30328_1_gram65_left.bind (run row30328Orientation.signs 27 0x7053537075305320321053b731b7b3a5a3725320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_1_gram66_run0 := by decide +kernel

private theorem box30328_1_gram66_run : box30328_1_gram65_left.bind (run row30328Orientation.signs 27 0x7053537075305320321053b731b7b3a5a3725320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_1_gram66_run0 :=
  box30328_1_gram66_run0_eq

def box30328_1_gram66 : Tree 12 := .close 27 0x7053537075305320321053b731b7b3a5a3725320321053a7a37231723270721071a572a0a1b771a5a07272a07120a1b7a07272a07120
private theorem box30328_1_gram66_checked : box30328_1_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram66_run (by decide +kernel)

private def box30328_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram65_right.bind (run row30328Orientation.signs 32 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b07380536572a372a172a072607272a032708230532053a7b37671a5a372a07272a063703270a1b771a5a072607272a0a1b76372a07272a07120a073a072327072507230))).map Grid.toRows)
private def box30328_1_gram67_run0 : Option (Grid 12) := box30328_1_gram67_run0Rows.map Grid.ofRows
private theorem box30328_1_gram67_run0_eq : (box30328_1_gram65_right.bind (run row30328Orientation.signs 32 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b07380536572a372a172a072607272a032708230532053a7b37671a5a372a07272a063703270a1b771a5a072607272a0a1b76372a07272a07120a073a072327072507230)) = box30328_1_gram67_run0 := by decide +kernel

private def box30328_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram67_run0.bind (run row30328Orientation.signs 32 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b0738053))).map Grid.toRows)
private def box30328_1_gram67_run32 : Option (Grid 12) := box30328_1_gram67_run32Rows.map Grid.ofRows
private theorem box30328_1_gram67_run32_eq : (box30328_1_gram67_run0.bind (run row30328Orientation.signs 32 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b0738053)) = box30328_1_gram67_run32 := by decide +kernel

private def box30328_1_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram67_run32.bind (run row30328Orientation.signs 4 0x2076768572858265))).map Grid.toRows)
private def box30328_1_gram67_run64 : Option (Grid 12) := box30328_1_gram67_run64Rows.map Grid.ofRows
private theorem box30328_1_gram67_run64_eq : (box30328_1_gram67_run32.bind (run row30328Orientation.signs 4 0x2076768572858265)) = box30328_1_gram67_run64 := by decide +kernel

private theorem box30328_1_gram67_run : box30328_1_gram65_right.bind (run row30328Orientation.signs 68 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b07380536572a372a172a072607272a032708230532053a7b37671a5a372a07272a063703270a1b771a5a072607272a0a1b76372a07272a07120a073a072327072507230) = box30328_1_gram67_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b07380536572a372a172a072607272a032708230532053a7b37671a5a372a07272a063703270a1b771a5a072607272a0a1b76372a07272a07120a073a072327072507230 box30328_1_gram67_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b0738053 box30328_1_gram67_run32_eq (box30328_1_gram67_run64_eq))

def box30328_1_gram67 : Tree 12 := .close 68 0x20767685728582656583607387638563726387538653825363726072763265325320321063b853b731b782b6b3a571a5a372a17272a086505320b210321031b7b3a571a5b07380536572a372a172a072607272a032708230532053a7b37671a5a372a07272a063703270a1b771a5a072607272a0a1b76372a07272a07120a073a072327072507230
private theorem box30328_1_gram67_checked : box30328_1_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram67_run (by decide +kernel)

def box30328_1_gram65 : Tree 12 := .split 1 0x2150 0 7 (132902723294452) box30328_1_gram66 box30328_1_gram67
private theorem box30328_1_gram65_checked : box30328_1_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram65_run box30328_1_gram65_left_eq box30328_1_gram65_right_eq box30328_1_gram66_checked box30328_1_gram67_checked

def box30328_1_gram61 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (85399659460456) box30328_1_gram62 box30328_1_gram65
private theorem box30328_1_gram61_checked : box30328_1_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram53_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram61_run box30328_1_gram61_left_eq box30328_1_gram61_right_eq box30328_1_gram62_checked box30328_1_gram65_checked

def box30328_1_gram53 : Tree 12 := .split 2 0xb0838073 5 7 (-157934932433951) box30328_1_gram54 box30328_1_gram61
private theorem box30328_1_gram53_checked : box30328_1_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram53_run box30328_1_gram53_left_eq box30328_1_gram53_right_eq box30328_1_gram54_checked box30328_1_gram61_checked

private def box30328_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230))).map Grid.toRows)
private def box30328_1_gram68_run0 : Option (Grid 12) := box30328_1_gram68_run0Rows.map Grid.ofRows
private theorem box30328_1_gram68_run0_eq : (box30328_1_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230)) = box30328_1_gram68_run0 := by decide +kernel

private theorem box30328_1_gram68_run : box30328_1_gram52_right.bind (run row30328Orientation.signs 3 0x72a6a6727230) = box30328_1_gram68_run0 :=
  box30328_1_gram68_run0_eq

private def box30328_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram68_run0 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram68_left : Option (Grid 12) := box30328_1_gram68_leftRows.map Grid.ofRows
private theorem box30328_1_gram68_left_eq : splitChild? row30328Orientation.signs box30328_1_gram68_run0 0 0 5 7 (-157934932433951) false = box30328_1_gram68_left := by decide +kernel

private def box30328_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram68_run0 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram68_right : Option (Grid 12) := box30328_1_gram68_rightRows.map Grid.ofRows
private theorem box30328_1_gram68_right_eq : splitChild? row30328Orientation.signs box30328_1_gram68_run0 0 0 5 7 (-157934932433951) true = box30328_1_gram68_right := by decide +kernel

private def box30328_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram68_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5))).map Grid.toRows)
private def box30328_1_gram69_run0 : Option (Grid 12) := box30328_1_gram69_run0Rows.map Grid.ofRows
private theorem box30328_1_gram69_run0_eq : (box30328_1_gram68_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5)) = box30328_1_gram69_run0 := by decide +kernel

private theorem box30328_1_gram69_run : box30328_1_gram68_left.bind (run row30328Orientation.signs 5 0x723032a7a372327072a5) = box30328_1_gram69_run0 :=
  box30328_1_gram69_run0_eq

def box30328_1_gram69 : Tree 12 := .close 5 0x723032a7a372327072a5
private theorem box30328_1_gram69_checked : box30328_1_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram69_run (by decide +kernel)

private def box30328_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram68_right.bind (run row30328Orientation.signs 7 0xa062a073a3726072327072a6a672))).map Grid.toRows)
private def box30328_1_gram70_run0 : Option (Grid 12) := box30328_1_gram70_run0Rows.map Grid.ofRows
private theorem box30328_1_gram70_run0_eq : (box30328_1_gram68_right.bind (run row30328Orientation.signs 7 0xa062a073a3726072327072a6a672)) = box30328_1_gram70_run0 := by decide +kernel

private theorem box30328_1_gram70_run : box30328_1_gram68_right.bind (run row30328Orientation.signs 7 0xa062a073a3726072327072a6a672) = box30328_1_gram70_run0 :=
  box30328_1_gram70_run0_eq

private def box30328_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_run0 0 0 0 5 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram70_left : Option (Grid 12) := box30328_1_gram70_leftRows.map Grid.ofRows
private theorem box30328_1_gram70_left_eq : splitChild? row30328Orientation.signs box30328_1_gram70_run0 0 0 0 5 (85399659460456) false = box30328_1_gram70_left := by decide +kernel

private def box30328_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_run0 0 0 0 5 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram70_right : Option (Grid 12) := box30328_1_gram70_rightRows.map Grid.ofRows
private theorem box30328_1_gram70_right_eq : splitChild? row30328Orientation.signs box30328_1_gram70_run0 0 0 0 5 (85399659460456) true = box30328_1_gram70_right := by decide +kernel

private theorem box30328_1_gram71_run : box30328_1_gram70_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram70_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram70_left

private def box30328_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_left 0 0 0 7 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram71_left : Option (Grid 12) := box30328_1_gram71_leftRows.map Grid.ofRows
private theorem box30328_1_gram71_left_eq : splitChild? row30328Orientation.signs box30328_1_gram70_left 0 0 0 7 (180405787128448) false = box30328_1_gram71_left := by decide +kernel

private def box30328_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_left 0 0 0 7 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram71_right : Option (Grid 12) := box30328_1_gram71_rightRows.map Grid.ofRows
private theorem box30328_1_gram71_right_eq : splitChild? row30328Orientation.signs box30328_1_gram70_left 0 0 0 7 (180405787128448) true = box30328_1_gram71_right := by decide +kernel

private def box30328_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram71_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_1_gram72_run0 : Option (Grid 12) := box30328_1_gram72_run0Rows.map Grid.ofRows
private theorem box30328_1_gram72_run0_eq : (box30328_1_gram71_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_1_gram72_run0 := by decide +kernel

private theorem box30328_1_gram72_run : box30328_1_gram71_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_1_gram72_run0 :=
  box30328_1_gram72_run0_eq

def box30328_1_gram72 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_1_gram72_checked : box30328_1_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram72_run (by decide +kernel)

private def box30328_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram71_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_1_gram73_run0 : Option (Grid 12) := box30328_1_gram73_run0Rows.map Grid.ofRows
private theorem box30328_1_gram73_run0_eq : (box30328_1_gram71_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_1_gram73_run0 := by decide +kernel

private theorem box30328_1_gram73_run : box30328_1_gram71_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_1_gram73_run0 :=
  box30328_1_gram73_run0_eq

def box30328_1_gram73 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_1_gram73_checked : box30328_1_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram71_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram73_run (by decide +kernel)

def box30328_1_gram71 : Tree 12 := .split 0 0x0 0 7 (180405787128448) box30328_1_gram72 box30328_1_gram73
private theorem box30328_1_gram71_checked : box30328_1_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram70_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram71_run box30328_1_gram71_left_eq box30328_1_gram71_right_eq box30328_1_gram72_checked box30328_1_gram73_checked

private theorem box30328_1_gram74_run : box30328_1_gram70_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram70_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram70_right

private def box30328_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_right 0 0 0 7 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram74_left : Option (Grid 12) := box30328_1_gram74_leftRows.map Grid.ofRows
private theorem box30328_1_gram74_left_eq : splitChild? row30328Orientation.signs box30328_1_gram70_right 0 0 0 7 (180405787128448) false = box30328_1_gram74_left := by decide +kernel

private def box30328_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram70_right 0 0 0 7 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram74_right : Option (Grid 12) := box30328_1_gram74_rightRows.map Grid.ofRows
private theorem box30328_1_gram74_right_eq : splitChild? row30328Orientation.signs box30328_1_gram70_right 0 0 0 7 (180405787128448) true = box30328_1_gram74_right := by decide +kernel

private def box30328_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram74_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270))).map Grid.toRows)
private def box30328_1_gram75_run0 : Option (Grid 12) := box30328_1_gram75_run0Rows.map Grid.ofRows
private theorem box30328_1_gram75_run0_eq : (box30328_1_gram74_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270)) = box30328_1_gram75_run0 := by decide +kernel

private theorem box30328_1_gram75_run : box30328_1_gram74_left.bind (run row30328Orientation.signs 8 0xa270723032a7a073a37272a0a2703270) = box30328_1_gram75_run0 :=
  box30328_1_gram75_run0_eq

def box30328_1_gram75 : Tree 12 := .close 8 0xa270723032a7a073a37272a0a2703270
private theorem box30328_1_gram75_checked : box30328_1_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram75_run (by decide +kernel)

private def box30328_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram74_right.bind (run row30328Orientation.signs 3 0xa27332707230))).map Grid.toRows)
private def box30328_1_gram76_run0 : Option (Grid 12) := box30328_1_gram76_run0Rows.map Grid.ofRows
private theorem box30328_1_gram76_run0_eq : (box30328_1_gram74_right.bind (run row30328Orientation.signs 3 0xa27332707230)) = box30328_1_gram76_run0 := by decide +kernel

private theorem box30328_1_gram76_run : box30328_1_gram74_right.bind (run row30328Orientation.signs 3 0xa27332707230) = box30328_1_gram76_run0 :=
  box30328_1_gram76_run0_eq

def box30328_1_gram76 : Tree 12 := .close 3 0xa27332707230
private theorem box30328_1_gram76_checked : box30328_1_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram74_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram76_run (by decide +kernel)

def box30328_1_gram74 : Tree 12 := .split 0 0x0 0 7 (180405787128448) box30328_1_gram75 box30328_1_gram76
private theorem box30328_1_gram74_checked : box30328_1_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram70_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram74_run box30328_1_gram74_left_eq box30328_1_gram74_right_eq box30328_1_gram75_checked box30328_1_gram76_checked

def box30328_1_gram70 : Tree 12 := .split 7 0xa062a073a3726072327072a6a672 0 5 (85399659460456) box30328_1_gram71 box30328_1_gram74
private theorem box30328_1_gram70_checked : box30328_1_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram68_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram70_run box30328_1_gram70_left_eq box30328_1_gram70_right_eq box30328_1_gram71_checked box30328_1_gram74_checked

def box30328_1_gram68 : Tree 12 := .split 3 0x72a6a6727230 5 7 (-157934932433951) box30328_1_gram69 box30328_1_gram70
private theorem box30328_1_gram68_checked : box30328_1_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram68_run box30328_1_gram68_left_eq box30328_1_gram68_right_eq box30328_1_gram69_checked box30328_1_gram70_checked

def box30328_1_gram52 : Tree 12 := .split 0 0x0 0 7 (156654255211450) box30328_1_gram53 box30328_1_gram68
private theorem box30328_1_gram52_checked : box30328_1_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram52_run box30328_1_gram52_left_eq box30328_1_gram52_right_eq box30328_1_gram53_checked box30328_1_gram68_checked

def box30328_1_gram38 : Tree 12 := .split 1 0x72a5 0 5 (61648127543458) box30328_1_gram39 box30328_1_gram52
private theorem box30328_1_gram38_checked : box30328_1_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram38_run box30328_1_gram38_left_eq box30328_1_gram38_right_eq box30328_1_gram39_checked box30328_1_gram52_checked

private def box30328_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram37_right.bind (run row30328Orientation.signs 11 0x8073a8b753b7b3a7b2a687b5a6b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_1_gram77_run0 : Option (Grid 12) := box30328_1_gram77_run0Rows.map Grid.ofRows
private theorem box30328_1_gram77_run0_eq : (box30328_1_gram37_right.bind (run row30328Orientation.signs 11 0x8073a8b753b7b3a7b2a687b5a6b5ba7575a665b765a7)) = box30328_1_gram77_run0 := by decide +kernel

private theorem box30328_1_gram77_run : box30328_1_gram37_right.bind (run row30328Orientation.signs 11 0x8073a8b753b7b3a7b2a687b5a6b5ba7575a665b765a7) = box30328_1_gram77_run0 :=
  box30328_1_gram77_run0_eq

private def box30328_1_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram77_run0 0 0 0 5 (61648127543458) false).map Grid.toRows)
private def box30328_1_gram77_left : Option (Grid 12) := box30328_1_gram77_leftRows.map Grid.ofRows
private theorem box30328_1_gram77_left_eq : splitChild? row30328Orientation.signs box30328_1_gram77_run0 0 0 0 5 (61648127543458) false = box30328_1_gram77_left := by decide +kernel

private def box30328_1_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram77_run0 0 0 0 5 (61648127543458) true).map Grid.toRows)
private def box30328_1_gram77_right : Option (Grid 12) := box30328_1_gram77_rightRows.map Grid.ofRows
private theorem box30328_1_gram77_right_eq : splitChild? row30328Orientation.signs box30328_1_gram77_run0 0 0 0 5 (61648127543458) true = box30328_1_gram77_right := by decide +kernel

private def box30328_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram77_left.bind (run row30328Orientation.signs 28 0xb1303120b3103210b3a7b0a7a0857085ba7575837083318087508150a320532031203210a8b7a0b5a085b08370838073b051502187502150))).map Grid.toRows)
private def box30328_1_gram78_run0 : Option (Grid 12) := box30328_1_gram78_run0Rows.map Grid.ofRows
private theorem box30328_1_gram78_run0_eq : (box30328_1_gram77_left.bind (run row30328Orientation.signs 28 0xb1303120b3103210b3a7b0a7a0857085ba7575837083318087508150a320532031203210a8b7a0b5a085b08370838073b051502187502150)) = box30328_1_gram78_run0 := by decide +kernel

private theorem box30328_1_gram78_run : box30328_1_gram77_left.bind (run row30328Orientation.signs 28 0xb1303120b3103210b3a7b0a7a0857085ba7575837083318087508150a320532031203210a8b7a0b5a085b08370838073b051502187502150) = box30328_1_gram78_run0 :=
  box30328_1_gram78_run0_eq

def box30328_1_gram78 : Tree 12 := .close 28 0xb1303120b3103210b3a7b0a7a0857085ba7575837083318087508150a320532031203210a8b7a0b5a085b08370838073b051502187502150
private theorem box30328_1_gram78_checked : box30328_1_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram77_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram78_run (by decide +kernel)

private def box30328_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram77_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150))).map Grid.toRows)
private def box30328_1_gram79_run0 : Option (Grid 12) := box30328_1_gram79_run0Rows.map Grid.ofRows
private theorem box30328_1_gram79_run0_eq : (box30328_1_gram77_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150)) = box30328_1_gram79_run0 := by decide +kernel

private theorem box30328_1_gram79_run : box30328_1_gram77_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150) = box30328_1_gram79_run0 :=
  box30328_1_gram79_run0_eq

private def box30328_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram79_run0 0 0 0 7 (156654255211450) false).map Grid.toRows)
private def box30328_1_gram79_left : Option (Grid 12) := box30328_1_gram79_leftRows.map Grid.ofRows
private theorem box30328_1_gram79_left_eq : splitChild? row30328Orientation.signs box30328_1_gram79_run0 0 0 0 7 (156654255211450) false = box30328_1_gram79_left := by decide +kernel

private def box30328_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram79_run0 0 0 0 7 (156654255211450) true).map Grid.toRows)
private def box30328_1_gram79_right : Option (Grid 12) := box30328_1_gram79_rightRows.map Grid.ofRows
private theorem box30328_1_gram79_right_eq : splitChild? row30328Orientation.signs box30328_1_gram79_run0 0 0 0 7 (156654255211450) true = box30328_1_gram79_right := by decide +kernel

private def box30328_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram79_left.bind (run row30328Orientation.signs 14 0x8230321082b680733180875086508150b210b0a7a085a87580738750))).map Grid.toRows)
private def box30328_1_gram80_run0 : Option (Grid 12) := box30328_1_gram80_run0Rows.map Grid.ofRows
private theorem box30328_1_gram80_run0_eq : (box30328_1_gram79_left.bind (run row30328Orientation.signs 14 0x8230321082b680733180875086508150b210b0a7a085a87580738750)) = box30328_1_gram80_run0 := by decide +kernel

private theorem box30328_1_gram80_run : box30328_1_gram79_left.bind (run row30328Orientation.signs 14 0x8230321082b680733180875086508150b210b0a7a085a87580738750) = box30328_1_gram80_run0 :=
  box30328_1_gram80_run0_eq

def box30328_1_gram80 : Tree 12 := .close 14 0x8230321082b680733180875086508150b210b0a7a085a87580738750
private theorem box30328_1_gram80_checked : box30328_1_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram80_run (by decide +kernel)

private def box30328_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram79_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_1_gram81_run0 : Option (Grid 12) := box30328_1_gram81_run0Rows.map Grid.ofRows
private theorem box30328_1_gram81_run0_eq : (box30328_1_gram79_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_1_gram81_run0 := by decide +kernel

private theorem box30328_1_gram81_run : box30328_1_gram79_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_1_gram81_run0 :=
  box30328_1_gram81_run0_eq

private def box30328_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram81_run0 0 0 5 7 (-69238149619916) false).map Grid.toRows)
private def box30328_1_gram81_left : Option (Grid 12) := box30328_1_gram81_leftRows.map Grid.ofRows
private theorem box30328_1_gram81_left_eq : splitChild? row30328Orientation.signs box30328_1_gram81_run0 0 0 5 7 (-69238149619916) false = box30328_1_gram81_left := by decide +kernel

private def box30328_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram81_run0 0 0 5 7 (-69238149619916) true).map Grid.toRows)
private def box30328_1_gram81_right : Option (Grid 12) := box30328_1_gram81_rightRows.map Grid.ofRows
private theorem box30328_1_gram81_right_eq : splitChild? row30328Orientation.signs box30328_1_gram81_run0 0 0 5 7 (-69238149619916) true = box30328_1_gram81_right := by decide +kernel

private def box30328_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram81_left.bind (run row30328Orientation.signs 15 0xb3a78073873080738730807387308073873072a68073a6b7a3b787b5ba75))).map Grid.toRows)
private def box30328_1_gram82_run0 : Option (Grid 12) := box30328_1_gram82_run0Rows.map Grid.ofRows
private theorem box30328_1_gram82_run0_eq : (box30328_1_gram81_left.bind (run row30328Orientation.signs 15 0xb3a78073873080738730807387308073873072a68073a6b7a3b787b5ba75)) = box30328_1_gram82_run0 := by decide +kernel

private theorem box30328_1_gram82_run : box30328_1_gram81_left.bind (run row30328Orientation.signs 15 0xb3a78073873080738730807387308073873072a68073a6b7a3b787b5ba75) = box30328_1_gram82_run0 :=
  box30328_1_gram82_run0_eq

private def box30328_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram82_run0 0 0 0 5 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram82_left : Option (Grid 12) := box30328_1_gram82_leftRows.map Grid.ofRows
private theorem box30328_1_gram82_left_eq : splitChild? row30328Orientation.signs box30328_1_gram82_run0 0 0 0 5 (85399659460456) false = box30328_1_gram82_left := by decide +kernel

private def box30328_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram82_run0 0 0 0 5 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram82_right : Option (Grid 12) := box30328_1_gram82_rightRows.map Grid.ofRows
private theorem box30328_1_gram82_right_eq : splitChild? row30328Orientation.signs box30328_1_gram82_run0 0 0 0 5 (85399659460456) true = box30328_1_gram82_right := by decide +kernel

private def box30328_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram82_left.bind (run row30328Orientation.signs 8 0xa273a3203210a0b5b083318081502150))).map Grid.toRows)
private def box30328_1_gram83_run0 : Option (Grid 12) := box30328_1_gram83_run0Rows.map Grid.ofRows
private theorem box30328_1_gram83_run0_eq : (box30328_1_gram82_left.bind (run row30328Orientation.signs 8 0xa273a3203210a0b5b083318081502150)) = box30328_1_gram83_run0 := by decide +kernel

private theorem box30328_1_gram83_run : box30328_1_gram82_left.bind (run row30328Orientation.signs 8 0xa273a3203210a0b5b083318081502150) = box30328_1_gram83_run0 :=
  box30328_1_gram83_run0_eq

def box30328_1_gram83 : Tree 12 := .close 8 0xa273a3203210a0b5b083318081502150
private theorem box30328_1_gram83_checked : box30328_1_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram83_run (by decide +kernel)

private def box30328_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram82_right.bind (run row30328Orientation.signs 6 0xa273a3203210a07331808150))).map Grid.toRows)
private def box30328_1_gram84_run0 : Option (Grid 12) := box30328_1_gram84_run0Rows.map Grid.ofRows
private theorem box30328_1_gram84_run0_eq : (box30328_1_gram82_right.bind (run row30328Orientation.signs 6 0xa273a3203210a07331808150)) = box30328_1_gram84_run0 := by decide +kernel

private theorem box30328_1_gram84_run : box30328_1_gram82_right.bind (run row30328Orientation.signs 6 0xa273a3203210a07331808150) = box30328_1_gram84_run0 :=
  box30328_1_gram84_run0_eq

def box30328_1_gram84 : Tree 12 := .close 6 0xa273a3203210a07331808150
private theorem box30328_1_gram84_checked : box30328_1_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram84_run (by decide +kernel)

def box30328_1_gram82 : Tree 12 := .split 15 0xb3a78073873080738730807387308073873072a68073a6b7a3b787b5ba75 0 5 (85399659460456) box30328_1_gram83 box30328_1_gram84
private theorem box30328_1_gram82_checked : box30328_1_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram82_run box30328_1_gram82_left_eq box30328_1_gram82_right_eq box30328_1_gram83_checked box30328_1_gram84_checked

private def box30328_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram81_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_1_gram85_run0 : Option (Grid 12) := box30328_1_gram85_run0Rows.map Grid.ofRows
private theorem box30328_1_gram85_run0_eq : (box30328_1_gram81_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_1_gram85_run0 := by decide +kernel

private theorem box30328_1_gram85_run : box30328_1_gram81_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_1_gram85_run0 :=
  box30328_1_gram85_run0_eq

def box30328_1_gram85 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_1_gram85_checked : box30328_1_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram85_run (by decide +kernel)

def box30328_1_gram81 : Tree 12 := .split 1 0x7230 5 7 (-69238149619916) box30328_1_gram82 box30328_1_gram85
private theorem box30328_1_gram81_checked : box30328_1_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram81_run box30328_1_gram81_left_eq box30328_1_gram81_right_eq box30328_1_gram82_checked box30328_1_gram85_checked

def box30328_1_gram79 : Tree 12 := .split 5 0x31203210b05260522150 0 7 (156654255211450) box30328_1_gram80 box30328_1_gram81
private theorem box30328_1_gram79_checked : box30328_1_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram77_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram79_run box30328_1_gram79_left_eq box30328_1_gram79_right_eq box30328_1_gram80_checked box30328_1_gram81_checked

def box30328_1_gram77 : Tree 12 := .split 11 0x8073a8b753b7b3a7b2a687b5a6b5ba7575a665b765a7 0 5 (61648127543458) box30328_1_gram78 box30328_1_gram79
private theorem box30328_1_gram77_checked : box30328_1_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram77_run box30328_1_gram77_left_eq box30328_1_gram77_right_eq box30328_1_gram78_checked box30328_1_gram79_checked

def box30328_1_gram37 : Tree 12 := .split 2 0xa0737230 5 7 (-111712545822455) box30328_1_gram38 box30328_1_gram77
theorem box30328_1_gram37_checked : box30328_1_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram37_run box30328_1_gram37_left_eq box30328_1_gram37_right_eq box30328_1_gram38_checked box30328_1_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

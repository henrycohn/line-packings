module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_3_gram37_run0 : Option (Grid 12) := box30328_3_gram37_run0Rows.map Grid.ofRows
private theorem box30328_3_gram37_run0_eq : (box30328_3_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_3_gram37_run0 := by decide +kernel

private theorem box30328_3_gram37_run : box30328_3_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_3_gram37_run0 :=
  box30328_3_gram37_run0_eq

private def box30328_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram37_run0 0 0 5 7 (-112796479525265) false).map Grid.toRows)
private def box30328_3_gram37_left : Option (Grid 12) := box30328_3_gram37_leftRows.map Grid.ofRows
private theorem box30328_3_gram37_left_eq : splitChild? row30328Orientation.signs box30328_3_gram37_run0 0 0 5 7 (-112796479525265) false = box30328_3_gram37_left := by decide +kernel

private def box30328_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram37_run0 0 0 5 7 (-112796479525265) true).map Grid.toRows)
private def box30328_3_gram37_right : Option (Grid 12) := box30328_3_gram37_rightRows.map Grid.ofRows
private theorem box30328_3_gram37_right_eq : splitChild? row30328Orientation.signs box30328_3_gram37_run0 0 0 5 7 (-112796479525265) true = box30328_3_gram37_right := by decide +kernel

private def box30328_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram37_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_3_gram38_run0 : Option (Grid 12) := box30328_3_gram38_run0Rows.map Grid.ofRows
private theorem box30328_3_gram38_run0_eq : (box30328_3_gram37_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_3_gram38_run0 := by decide +kernel

private theorem box30328_3_gram38_run : box30328_3_gram37_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_3_gram38_run0 :=
  box30328_3_gram38_run0_eq

private def box30328_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram38_run0 0 0 0 7 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram38_left : Option (Grid 12) := box30328_3_gram38_leftRows.map Grid.ofRows
private theorem box30328_3_gram38_left_eq : splitChild? row30328Orientation.signs box30328_3_gram38_run0 0 0 0 7 (157199288622896) false = box30328_3_gram38_left := by decide +kernel

private def box30328_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram38_run0 0 0 0 7 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram38_right : Option (Grid 12) := box30328_3_gram38_rightRows.map Grid.ofRows
private theorem box30328_3_gram38_right_eq : splitChild? row30328Orientation.signs box30328_3_gram38_run0 0 0 0 7 (157199288622896) true = box30328_3_gram38_right := by decide +kernel

private def box30328_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram38_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_3_gram39_run0 : Option (Grid 12) := box30328_3_gram39_run0Rows.map Grid.ofRows
private theorem box30328_3_gram39_run0_eq : (box30328_3_gram38_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_3_gram39_run0 := by decide +kernel

private theorem box30328_3_gram39_run : box30328_3_gram38_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_3_gram39_run0 :=
  box30328_3_gram39_run0_eq

private def box30328_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram39_run0 0 0 0 5 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram39_left : Option (Grid 12) := box30328_3_gram39_leftRows.map Grid.ofRows
private theorem box30328_3_gram39_left_eq : splitChild? row30328Orientation.signs box30328_3_gram39_run0 0 0 0 5 (62544355963930) false = box30328_3_gram39_left := by decide +kernel

private def box30328_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram39_run0 0 0 0 5 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram39_right : Option (Grid 12) := box30328_3_gram39_rightRows.map Grid.ofRows
private theorem box30328_3_gram39_right_eq : splitChild? row30328Orientation.signs box30328_3_gram39_run0 0 0 0 5 (62544355963930) true = box30328_3_gram39_right := by decide +kernel

private def box30328_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram39_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
private def box30328_3_gram40_run0 : Option (Grid 12) := box30328_3_gram40_run0Rows.map Grid.ofRows
private theorem box30328_3_gram40_run0_eq : (box30328_3_gram39_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_3_gram40_run0 := by decide +kernel

private theorem box30328_3_gram40_run : box30328_3_gram39_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_3_gram40_run0 :=
  box30328_3_gram40_run0_eq

private def box30328_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram40_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram40_left : Option (Grid 12) := box30328_3_gram40_leftRows.map Grid.ofRows
private theorem box30328_3_gram40_left_eq : splitChild? row30328Orientation.signs box30328_3_gram40_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram40_left := by decide +kernel

private def box30328_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram40_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram40_right : Option (Grid 12) := box30328_3_gram40_rightRows.map Grid.ofRows
private theorem box30328_3_gram40_right_eq : splitChild? row30328Orientation.signs box30328_3_gram40_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram40_right := by decide +kernel

private def box30328_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram40_left.bind (run row30328Orientation.signs 12 0x50212150502121505021215050212150b2a5ba7550212150))).map Grid.toRows)
private def box30328_3_gram41_run0 : Option (Grid 12) := box30328_3_gram41_run0Rows.map Grid.ofRows
private theorem box30328_3_gram41_run0_eq : (box30328_3_gram40_left.bind (run row30328Orientation.signs 12 0x50212150502121505021215050212150b2a5ba7550212150)) = box30328_3_gram41_run0 := by decide +kernel

private theorem box30328_3_gram41_run : box30328_3_gram40_left.bind (run row30328Orientation.signs 12 0x50212150502121505021215050212150b2a5ba7550212150) = box30328_3_gram41_run0 :=
  box30328_3_gram41_run0_eq

private def box30328_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram41_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram41_left : Option (Grid 12) := box30328_3_gram41_leftRows.map Grid.ofRows
private theorem box30328_3_gram41_left_eq : splitChild? row30328Orientation.signs box30328_3_gram41_run0 0 0 0 7 (133535555458154) false = box30328_3_gram41_left := by decide +kernel

private def box30328_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram41_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram41_right : Option (Grid 12) := box30328_3_gram41_rightRows.map Grid.ofRows
private theorem box30328_3_gram41_right_eq : splitChild? row30328Orientation.signs box30328_3_gram41_run0 0 0 0 7 (133535555458154) true = box30328_3_gram41_right := by decide +kernel

private def box30328_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram41_left.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a032a0ba5071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_3_gram42_run0 : Option (Grid 12) := box30328_3_gram42_run0Rows.map Grid.ofRows
private theorem box30328_3_gram42_run0_eq : (box30328_3_gram41_left.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a032a0ba5071203120b073b3a2a372a07232707250)) = box30328_3_gram42_run0 := by decide +kernel

private theorem box30328_3_gram42_run : box30328_3_gram41_left.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a032a0ba5071203120b073b3a2a372a07232707250) = box30328_3_gram42_run0 :=
  box30328_3_gram42_run0_eq

def box30328_3_gram42 : Tree 12 := .close 17 0x5320321053b731b771a5a132b3a032a0ba5071203120b073b3a2a372a07232707250
private theorem box30328_3_gram42_checked : box30328_3_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram42_run (by decide +kernel)

private def box30328_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_3_gram43_run0 : Option (Grid 12) := box30328_3_gram43_run0Rows.map Grid.ofRows
private theorem box30328_3_gram43_run0_eq : (box30328_3_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230)) = box30328_3_gram43_run0 := by decide +kernel

private theorem box30328_3_gram43_run : box30328_3_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230) = box30328_3_gram43_run0 :=
  box30328_3_gram43_run0_eq

def box30328_3_gram43 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230
private theorem box30328_3_gram43_checked : box30328_3_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram43_run (by decide +kernel)

def box30328_3_gram41 : Tree 12 := .split 12 0x50212150502121505021215050212150b2a5ba7550212150 0 7 (133535555458154) box30328_3_gram42 box30328_3_gram43
private theorem box30328_3_gram41_checked : box30328_3_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram41_run box30328_3_gram41_left_eq box30328_3_gram41_right_eq box30328_3_gram42_checked box30328_3_gram43_checked

private def box30328_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram40_right.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_3_gram44_run0 : Option (Grid 12) := box30328_3_gram44_run0Rows.map Grid.ofRows
private theorem box30328_3_gram44_run0_eq : (box30328_3_gram40_right.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150)) = box30328_3_gram44_run0 := by decide +kernel

private theorem box30328_3_gram44_run : box30328_3_gram40_right.bind (run row30328Orientation.signs 10 0x5021215050212150502121505021215050212150) = box30328_3_gram44_run0 :=
  box30328_3_gram44_run0_eq

private def box30328_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram44_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram44_left : Option (Grid 12) := box30328_3_gram44_leftRows.map Grid.ofRows
private theorem box30328_3_gram44_left_eq : splitChild? row30328Orientation.signs box30328_3_gram44_run0 0 0 0 7 (133535555458154) false = box30328_3_gram44_left := by decide +kernel

private def box30328_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram44_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram44_right : Option (Grid 12) := box30328_3_gram44_rightRows.map Grid.ofRows
private theorem box30328_3_gram44_right_eq : splitChild? row30328Orientation.signs box30328_3_gram44_run0 0 0 0 7 (133535555458154) true = box30328_3_gram44_right := by decide +kernel

private def box30328_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_3_gram45_run0 : Option (Grid 12) := box30328_3_gram45_run0Rows.map Grid.ofRows
private theorem box30328_3_gram45_run0_eq : (box30328_3_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_3_gram45_run0 := by decide +kernel

private theorem box30328_3_gram45_run : box30328_3_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_3_gram45_run0 :=
  box30328_3_gram45_run0_eq

def box30328_3_gram45 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_3_gram45_checked : box30328_3_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram45_run (by decide +kernel)

private def box30328_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230))).map Grid.toRows)
private def box30328_3_gram46_run0 : Option (Grid 12) := box30328_3_gram46_run0Rows.map Grid.ofRows
private theorem box30328_3_gram46_run0_eq : (box30328_3_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230)) = box30328_3_gram46_run0 := by decide +kernel

private theorem box30328_3_gram46_run : box30328_3_gram44_right.bind (run row30328Orientation.signs 7 0x70a5a075a072a052a27072507230) = box30328_3_gram46_run0 :=
  box30328_3_gram46_run0_eq

def box30328_3_gram46 : Tree 12 := .close 7 0x70a5a075a072a052a27072507230
private theorem box30328_3_gram46_checked : box30328_3_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram46_run (by decide +kernel)

def box30328_3_gram44 : Tree 12 := .split 10 0x5021215050212150502121505021215050212150 0 7 (133535555458154) box30328_3_gram45 box30328_3_gram46
private theorem box30328_3_gram44_checked : box30328_3_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram44_run box30328_3_gram44_left_eq box30328_3_gram44_right_eq box30328_3_gram45_checked box30328_3_gram46_checked

def box30328_3_gram40 : Tree 12 := .split 2 0xa052b051 5 7 (-158661617238822) box30328_3_gram41 box30328_3_gram44
private theorem box30328_3_gram40_checked : box30328_3_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram40_run box30328_3_gram40_left_eq box30328_3_gram40_right_eq box30328_3_gram41_checked box30328_3_gram44_checked

private theorem box30328_3_gram47_run : box30328_3_gram39_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram39_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram39_right

private def box30328_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram39_right 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram47_left : Option (Grid 12) := box30328_3_gram47_leftRows.map Grid.ofRows
private theorem box30328_3_gram47_left_eq : splitChild? row30328Orientation.signs box30328_3_gram39_right 0 0 5 7 (-158661617238822) false = box30328_3_gram47_left := by decide +kernel

private def box30328_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram39_right 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram47_right : Option (Grid 12) := box30328_3_gram47_rightRows.map Grid.ofRows
private theorem box30328_3_gram47_right_eq : splitChild? row30328Orientation.signs box30328_3_gram39_right 0 0 5 7 (-158661617238822) true = box30328_3_gram47_right := by decide +kernel

private def box30328_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_3_gram48_run0 : Option (Grid 12) := box30328_3_gram48_run0Rows.map Grid.ofRows
private theorem box30328_3_gram48_run0_eq : (box30328_3_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_3_gram48_run0 := by decide +kernel

private theorem box30328_3_gram48_run : box30328_3_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_3_gram48_run0 :=
  box30328_3_gram48_run0_eq

private def box30328_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram48_run0 0 0 0 5 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram48_left : Option (Grid 12) := box30328_3_gram48_leftRows.map Grid.ofRows
private theorem box30328_3_gram48_left_eq : splitChild? row30328Orientation.signs box30328_3_gram48_run0 0 0 0 5 (86208089128671) false = box30328_3_gram48_left := by decide +kernel

private def box30328_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram48_run0 0 0 0 5 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram48_right : Option (Grid 12) := box30328_3_gram48_rightRows.map Grid.ofRows
private theorem box30328_3_gram48_right_eq : splitChild? row30328Orientation.signs box30328_3_gram48_run0 0 0 0 5 (86208089128671) true = box30328_3_gram48_right := by decide +kernel

private def box30328_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_3_gram49_run0 : Option (Grid 12) := box30328_3_gram49_run0Rows.map Grid.ofRows
private theorem box30328_3_gram49_run0_eq : (box30328_3_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_3_gram49_run0 := by decide +kernel

private theorem box30328_3_gram49_run : box30328_3_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_3_gram49_run0 :=
  box30328_3_gram49_run0_eq

private def box30328_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram49_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram49_left : Option (Grid 12) := box30328_3_gram49_leftRows.map Grid.ofRows
private theorem box30328_3_gram49_left_eq : splitChild? row30328Orientation.signs box30328_3_gram49_run0 0 0 0 7 (133535555458154) false = box30328_3_gram49_left := by decide +kernel

private def box30328_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram49_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram49_right : Option (Grid 12) := box30328_3_gram49_rightRows.map Grid.ofRows
private theorem box30328_3_gram49_right_eq : splitChild? row30328Orientation.signs box30328_3_gram49_run0 0 0 0 7 (133535555458154) true = box30328_3_gram49_right := by decide +kernel

private def box30328_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram49_left.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a07272a0a07272a0a072))).map Grid.toRows)
private def box30328_3_gram50_run0 : Option (Grid 12) := box30328_3_gram50_run0Rows.map Grid.ofRows
private theorem box30328_3_gram50_run0_eq : (box30328_3_gram49_left.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a07272a0a07272a0a072)) = box30328_3_gram50_run0 := by decide +kernel

private theorem box30328_3_gram50_run : box30328_3_gram49_left.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a07272a0a07272a0a072) = box30328_3_gram50_run0 :=
  box30328_3_gram50_run0_eq

private def box30328_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram50_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram50_left : Option (Grid 12) := box30328_3_gram50_leftRows.map Grid.ofRows
private theorem box30328_3_gram50_left_eq : splitChild? row30328Orientation.signs box30328_3_gram50_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram50_left := by decide +kernel

private def box30328_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram50_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram50_right : Option (Grid 12) := box30328_3_gram50_rightRows.map Grid.ofRows
private theorem box30328_3_gram50_right_eq : splitChild? row30328Orientation.signs box30328_3_gram50_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram50_right := by decide +kernel

private def box30328_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram50_left.bind (run row30328Orientation.signs 32 0x5320321053b7327672b531a5638565838653a3726372b35265b0a1b0b2505320b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270))).map Grid.toRows)
private def box30328_3_gram51_run0 : Option (Grid 12) := box30328_3_gram51_run0Rows.map Grid.ofRows
private theorem box30328_3_gram51_run0_eq : (box30328_3_gram50_left.bind (run row30328Orientation.signs 32 0x5320321053b7327672b531a5638565838653a3726372b35265b0a1b0b2505320b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270)) = box30328_3_gram51_run0 := by decide +kernel

private def box30328_3_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram51_run0.bind (run row30328Orientation.signs 6 0x5320321053b7327672b531a5))).map Grid.toRows)
private def box30328_3_gram51_run32 : Option (Grid 12) := box30328_3_gram51_run32Rows.map Grid.ofRows
private theorem box30328_3_gram51_run32_eq : (box30328_3_gram51_run0.bind (run row30328Orientation.signs 6 0x5320321053b7327672b531a5)) = box30328_3_gram51_run32 := by decide +kernel

private theorem box30328_3_gram51_run : box30328_3_gram50_left.bind (run row30328Orientation.signs 38 0x5320321053b7327672b531a5638565838653a3726372b35265b0a1b0b2505320b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270) = box30328_3_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x5320321053b7327672b531a5638565838653a3726372b35265b0a1b0b2505320b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270 box30328_3_gram51_run0_eq (box30328_3_gram51_run32_eq)

def box30328_3_gram51 : Tree 12 := .close 38 0x5320321053b7327672b531a5638565838653a3726372b35265b0a1b0b2505320b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270
private theorem box30328_3_gram51_checked : box30328_3_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram51_run (by decide +kernel)

private def box30328_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram50_right.bind (run row30328Orientation.signs 32 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b571a58053b3a2a372607272a08650b210321053b7a1b731b771a5b073b3a26572a3726072b052a0513270532071203120a1b7b2a571a5ba7572a03270a1207120))).map Grid.toRows)
private def box30328_3_gram52_run0 : Option (Grid 12) := box30328_3_gram52_run0Rows.map Grid.ofRows
private theorem box30328_3_gram52_run0_eq : (box30328_3_gram50_right.bind (run row30328Orientation.signs 32 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b571a58053b3a2a372607272a08650b210321053b7a1b731b771a5b073b3a26572a3726072b052a0513270532071203120a1b7b2a571a5ba7572a03270a1207120)) = box30328_3_gram52_run0 := by decide +kernel

private def box30328_3_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram52_run0.bind (run row30328Orientation.signs 16 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b5))).map Grid.toRows)
private def box30328_3_gram52_run32 : Option (Grid 12) := box30328_3_gram52_run32Rows.map Grid.ofRows
private theorem box30328_3_gram52_run32_eq : (box30328_3_gram52_run0.bind (run row30328Orientation.signs 16 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b5)) = box30328_3_gram52_run32 := by decide +kernel

private theorem box30328_3_gram52_run : box30328_3_gram50_right.bind (run row30328Orientation.signs 48 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b571a58053b3a2a372607272a08650b210321053b7a1b731b771a5b073b3a26572a3726072b052a0513270532071203120a1b7b2a571a5ba7572a03270a1207120) = box30328_3_gram52_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b571a58053b3a2a372607272a08650b210321053b7a1b731b771a5b073b3a26572a3726072b052a0513270532071203120a1b7b2a571a5ba7572a03270a1207120 box30328_3_gram52_run0_eq (box30328_3_gram52_run32_eq)

def box30328_3_gram52 : Tree 12 := .close 48 0x60b5b0756583b0735073705363726072865053207210321063b853b731b772b571a58053b3a2a372607272a08650b210321053b7a1b731b771a5b073b3a26572a3726072b052a0513270532071203120a1b7b2a571a5ba7572a03270a1207120
private theorem box30328_3_gram52_checked : box30328_3_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram52_run (by decide +kernel)

def box30328_3_gram50 : Tree 12 := .split 9 0xa07272a0a07272a0a07272a0a07272a0a072 5 7 (-181594186095601) box30328_3_gram51 box30328_3_gram52
private theorem box30328_3_gram50_checked : box30328_3_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram50_run box30328_3_gram50_left_eq box30328_3_gram50_right_eq box30328_3_gram51_checked box30328_3_gram52_checked

private def box30328_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram49_right.bind (run row30328Orientation.signs 29 0x763063b86072b3a072608650762065206073a0726072b05272a0b21063b8b073b3a08650b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_3_gram53_run0 : Option (Grid 12) := box30328_3_gram53_run0Rows.map Grid.ofRows
private theorem box30328_3_gram53_run0_eq : (box30328_3_gram49_right.bind (run row30328Orientation.signs 29 0x763063b86072b3a072608650762065206073a0726072b05272a0b21063b8b073b3a08650b073a0738073b3a26572a3726372a072607232707230)) = box30328_3_gram53_run0 := by decide +kernel

private theorem box30328_3_gram53_run : box30328_3_gram49_right.bind (run row30328Orientation.signs 29 0x763063b86072b3a072608650762065206073a0726072b05272a0b21063b8b073b3a08650b073a0738073b3a26572a3726372a072607232707230) = box30328_3_gram53_run0 :=
  box30328_3_gram53_run0_eq

def box30328_3_gram53 : Tree 12 := .close 29 0x763063b86072b3a072608650762065206073a0726072b05272a0b21063b8b073b3a08650b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_3_gram53_checked : box30328_3_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram53_run (by decide +kernel)

def box30328_3_gram49 : Tree 12 := .split 2 0xb0522150 0 7 (133535555458154) box30328_3_gram50 box30328_3_gram53
private theorem box30328_3_gram49_checked : box30328_3_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram49_run box30328_3_gram49_left_eq box30328_3_gram49_right_eq box30328_3_gram50_checked box30328_3_gram53_checked

private def box30328_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_3_gram54_run0 : Option (Grid 12) := box30328_3_gram54_run0Rows.map Grid.ofRows
private theorem box30328_3_gram54_run0_eq : (box30328_3_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_3_gram54_run0 := by decide +kernel

private theorem box30328_3_gram54_run : box30328_3_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_3_gram54_run0 :=
  box30328_3_gram54_run0_eq

private def box30328_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram54_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram54_left : Option (Grid 12) := box30328_3_gram54_leftRows.map Grid.ofRows
private theorem box30328_3_gram54_left_eq : splitChild? row30328Orientation.signs box30328_3_gram54_run0 0 0 0 7 (133535555458154) false = box30328_3_gram54_left := by decide +kernel

private def box30328_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram54_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram54_right : Option (Grid 12) := box30328_3_gram54_rightRows.map Grid.ofRows
private theorem box30328_3_gram54_right_eq : splitChild? row30328Orientation.signs box30328_3_gram54_run0 0 0 0 7 (133535555458154) true = box30328_3_gram54_right := by decide +kernel

private def box30328_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram54_left.bind (run row30328Orientation.signs 32 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a072a05172a0a120a07272a06372a07232707120))).map Grid.toRows)
private def box30328_3_gram55_run0 : Option (Grid 12) := box30328_3_gram55_run0Rows.map Grid.ofRows
private theorem box30328_3_gram55_run0_eq : (box30328_3_gram54_left.bind (run row30328Orientation.signs 32 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a072a05172a0a120a07272a06372a07232707120)) = box30328_3_gram55_run0 := by decide +kernel

private def box30328_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram55_run0.bind (run row30328Orientation.signs 32 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a0))).map Grid.toRows)
private def box30328_3_gram55_run32 : Option (Grid 12) := box30328_3_gram55_run32Rows.map Grid.ofRows
private theorem box30328_3_gram55_run32_eq : (box30328_3_gram55_run0.bind (run row30328Orientation.signs 32 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a0)) = box30328_3_gram55_run32 := by decide +kernel

private def box30328_3_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram55_run32.bind (run row30328Orientation.signs 30 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210))).map Grid.toRows)
private def box30328_3_gram55_run64 : Option (Grid 12) := box30328_3_gram55_run64Rows.map Grid.ofRows
private theorem box30328_3_gram55_run64_eq : (box30328_3_gram55_run32.bind (run row30328Orientation.signs 30 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210)) = box30328_3_gram55_run64 := by decide +kernel

private theorem box30328_3_gram55_run : box30328_3_gram54_left.bind (run row30328Orientation.signs 94 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a072a05172a0a120a07272a06372a07232707120) = box30328_3_gram55_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a072a05172a0a120a07272a06372a07232707120 box30328_3_gram55_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a0 box30328_3_gram55_run32_eq (box30328_3_gram55_run64_eq))

def box30328_3_gram55 : Tree 12 := .close 94 0x3120327631a5638565838563726386535382a372637276326532321063b853b782b672b531a586538253a372637265b0a1b0b370865082305320b210321063b853b731b772b571a5b073a0726072b3a072a0a120b210b073a372a072b052a051b3a072a032a08650a120b210b0736572a372a0726072b052a051b3a072a032a0a120b210b073a372a072a05172a03270a120b376a072a05172a06370a120a0726072a05172a0a120a072a05172a0a120a07272a06372a07232707120
private theorem box30328_3_gram55_checked : box30328_3_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram55_run (by decide +kernel)

private def box30328_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram54_right.bind (run row30328Orientation.signs 30 0x763063b86072b3a072608650652072b56073a372a0726072b052b21063b8b073b3a072a08650b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_3_gram56_run0 : Option (Grid 12) := box30328_3_gram56_run0Rows.map Grid.ofRows
private theorem box30328_3_gram56_run0_eq : (box30328_3_gram54_right.bind (run row30328Orientation.signs 30 0x763063b86072b3a072608650652072b56073a372a0726072b052b21063b8b073b3a072a08650b073a0738073b3a26572a3726372a072607232707230)) = box30328_3_gram56_run0 := by decide +kernel

private theorem box30328_3_gram56_run : box30328_3_gram54_right.bind (run row30328Orientation.signs 30 0x763063b86072b3a072608650652072b56073a372a0726072b052b21063b8b073b3a072a08650b073a0738073b3a26572a3726372a072607232707230) = box30328_3_gram56_run0 :=
  box30328_3_gram56_run0_eq

def box30328_3_gram56 : Tree 12 := .close 30 0x763063b86072b3a072608650652072b56073a372a0726072b052b21063b8b073b3a072a08650b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_3_gram56_checked : box30328_3_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram56_run (by decide +kernel)

def box30328_3_gram54 : Tree 12 := .split 3 0x3120b0522150 0 7 (133535555458154) box30328_3_gram55 box30328_3_gram56
private theorem box30328_3_gram54_checked : box30328_3_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram54_run box30328_3_gram54_left_eq box30328_3_gram54_right_eq box30328_3_gram55_checked box30328_3_gram56_checked

def box30328_3_gram48 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (86208089128671) box30328_3_gram49 box30328_3_gram54
private theorem box30328_3_gram48_checked : box30328_3_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram48_run box30328_3_gram48_left_eq box30328_3_gram48_right_eq box30328_3_gram49_checked box30328_3_gram54_checked

private def box30328_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_3_gram57_run0 : Option (Grid 12) := box30328_3_gram57_run0Rows.map Grid.ofRows
private theorem box30328_3_gram57_run0_eq : (box30328_3_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_3_gram57_run0 := by decide +kernel

private theorem box30328_3_gram57_run : box30328_3_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_3_gram57_run0 :=
  box30328_3_gram57_run0_eq

private def box30328_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram57_run0 0 0 0 5 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram57_left : Option (Grid 12) := box30328_3_gram57_leftRows.map Grid.ofRows
private theorem box30328_3_gram57_left_eq : splitChild? row30328Orientation.signs box30328_3_gram57_run0 0 0 0 5 (86208089128671) false = box30328_3_gram57_left := by decide +kernel

private def box30328_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram57_run0 0 0 0 5 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram57_right : Option (Grid 12) := box30328_3_gram57_rightRows.map Grid.ofRows
private theorem box30328_3_gram57_right_eq : splitChild? row30328Orientation.signs box30328_3_gram57_run0 0 0 0 5 (86208089128671) true = box30328_3_gram57_right := by decide +kernel

private def box30328_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram57_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_3_gram58_run0 : Option (Grid 12) := box30328_3_gram58_run0Rows.map Grid.ofRows
private theorem box30328_3_gram58_run0_eq : (box30328_3_gram57_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_3_gram58_run0 := by decide +kernel

private theorem box30328_3_gram58_run : box30328_3_gram57_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_3_gram58_run0 :=
  box30328_3_gram58_run0_eq

private def box30328_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram58_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram58_left : Option (Grid 12) := box30328_3_gram58_leftRows.map Grid.ofRows
private theorem box30328_3_gram58_left_eq : splitChild? row30328Orientation.signs box30328_3_gram58_run0 0 0 0 7 (133535555458154) false = box30328_3_gram58_left := by decide +kernel

private def box30328_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram58_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram58_right : Option (Grid 12) := box30328_3_gram58_rightRows.map Grid.ofRows
private theorem box30328_3_gram58_right_eq : splitChild? row30328Orientation.signs box30328_3_gram58_run0 0 0 0 7 (133535555458154) true = box30328_3_gram58_right := by decide +kernel

private def box30328_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram58_left.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5a372a17232705320712031207210321031b753a7b3a571a5a37272a032705320a1b753a771a5a372a072a05172a0327071203120a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0))).map Grid.toRows)
private def box30328_3_gram59_run0 : Option (Grid 12) := box30328_3_gram59_run0Rows.map Grid.ofRows
private theorem box30328_3_gram59_run0_eq : (box30328_3_gram58_left.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5a372a17232705320712031207210321031b753a7b3a571a5a37272a032705320a1b753a771a5a372a072a05172a0327071203120a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0)) = box30328_3_gram59_run0 := by decide +kernel

private def box30328_3_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram59_run0.bind (run row30328Orientation.signs 14 0x5320321053b731b7b3a571a5a372a172327053207120312072103210))).map Grid.toRows)
private def box30328_3_gram59_run32 : Option (Grid 12) := box30328_3_gram59_run32Rows.map Grid.ofRows
private theorem box30328_3_gram59_run32_eq : (box30328_3_gram59_run0.bind (run row30328Orientation.signs 14 0x5320321053b731b7b3a571a5a372a172327053207120312072103210)) = box30328_3_gram59_run32 := by decide +kernel

private theorem box30328_3_gram59_run : box30328_3_gram58_left.bind (run row30328Orientation.signs 46 0x5320321053b731b7b3a571a5a372a17232705320712031207210321031b753a7b3a571a5a37272a032705320a1b753a771a5a372a072a05172a0327071203120a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0) = box30328_3_gram59_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x5320321053b731b7b3a571a5a372a17232705320712031207210321031b753a7b3a571a5a37272a032705320a1b753a771a5a372a072a05172a0327071203120a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0 box30328_3_gram59_run0_eq (box30328_3_gram59_run32_eq)

def box30328_3_gram59 : Tree 12 := .close 46 0x5320321053b731b7b3a571a5a372a17232705320712031207210321031b753a7b3a571a5a37272a032705320a1b753a771a5a372a072a05172a0327071203120a1b771a5a07272a032707120a1b7a07272a07120a07272a0a07272a0
private theorem box30328_3_gram59_checked : box30328_3_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram58_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram59_run (by decide +kernel)

private def box30328_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram58_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5753053207120321053b7a1b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230))).map Grid.toRows)
private def box30328_3_gram60_run0 : Option (Grid 12) := box30328_3_gram60_run0Rows.map Grid.ofRows
private theorem box30328_3_gram60_run0_eq : (box30328_3_gram58_right.bind (run row30328Orientation.signs 32 0x5320321053b731b7b3a571a5753053207120321053b7a1b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230)) = box30328_3_gram60_run0 := by decide +kernel

private def box30328_3_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram60_run0.bind (run row30328Orientation.signs 4 0x5320321053b731b7))).map Grid.toRows)
private def box30328_3_gram60_run32 : Option (Grid 12) := box30328_3_gram60_run32Rows.map Grid.ofRows
private theorem box30328_3_gram60_run32_eq : (box30328_3_gram60_run0.bind (run row30328Orientation.signs 4 0x5320321053b731b7)) = box30328_3_gram60_run32 := by decide +kernel

private theorem box30328_3_gram60_run : box30328_3_gram58_right.bind (run row30328Orientation.signs 36 0x5320321053b731b7b3a571a5753053207120321053b7a1b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230) = box30328_3_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x5320321053b731b7b3a571a5753053207120321053b7a1b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230 box30328_3_gram60_run0_eq (box30328_3_gram60_run32_eq)

def box30328_3_gram60 : Tree 12 := .close 36 0x5320321053b731b7b3a571a5753053207120321053b7a1b731b7b3a571a5a37272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230
private theorem box30328_3_gram60_checked : box30328_3_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram60_run (by decide +kernel)

def box30328_3_gram58 : Tree 12 := .split 2 0xa0b52150 0 7 (133535555458154) box30328_3_gram59 box30328_3_gram60
private theorem box30328_3_gram58_checked : box30328_3_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram58_run box30328_3_gram58_left_eq box30328_3_gram58_right_eq box30328_3_gram59_checked box30328_3_gram60_checked

private def box30328_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram57_right.bind (run row30328Orientation.signs 3 0x3120a0522150))).map Grid.toRows)
private def box30328_3_gram61_run0 : Option (Grid 12) := box30328_3_gram61_run0Rows.map Grid.ofRows
private theorem box30328_3_gram61_run0_eq : (box30328_3_gram57_right.bind (run row30328Orientation.signs 3 0x3120a0522150)) = box30328_3_gram61_run0 := by decide +kernel

private theorem box30328_3_gram61_run : box30328_3_gram57_right.bind (run row30328Orientation.signs 3 0x3120a0522150) = box30328_3_gram61_run0 :=
  box30328_3_gram61_run0_eq

private def box30328_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram61_run0 0 0 0 7 (133535555458154) false).map Grid.toRows)
private def box30328_3_gram61_left : Option (Grid 12) := box30328_3_gram61_leftRows.map Grid.ofRows
private theorem box30328_3_gram61_left_eq : splitChild? row30328Orientation.signs box30328_3_gram61_run0 0 0 0 7 (133535555458154) false = box30328_3_gram61_left := by decide +kernel

private def box30328_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram61_run0 0 0 0 7 (133535555458154) true).map Grid.toRows)
private def box30328_3_gram61_right : Option (Grid 12) := box30328_3_gram61_rightRows.map Grid.ofRows
private theorem box30328_3_gram61_right_eq : splitChild? row30328Orientation.signs box30328_3_gram61_run0 0 0 0 7 (133535555458154) true = box30328_3_gram61_right := by decide +kernel

private def box30328_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram61_left.bind (run row30328Orientation.signs 32 0x7053537075305320321053b731b7b3a5a37253207210321071a531a5a37232a05320a12053a7a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_3_gram62_run0 : Option (Grid 12) := box30328_3_gram62_run0Rows.map Grid.ofRows
private theorem box30328_3_gram62_run0_eq : (box30328_3_gram61_left.bind (run row30328Orientation.signs 32 0x7053537075305320321053b731b7b3a5a37253207210321071a531a5a37232a05320a12053a7a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_3_gram62_run0 := by decide +kernel

private def box30328_3_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram62_run0.bind (run row30328Orientation.signs 3 0x705353707530))).map Grid.toRows)
private def box30328_3_gram62_run32 : Option (Grid 12) := box30328_3_gram62_run32Rows.map Grid.ofRows
private theorem box30328_3_gram62_run32_eq : (box30328_3_gram62_run0.bind (run row30328Orientation.signs 3 0x705353707530)) = box30328_3_gram62_run32 := by decide +kernel

private theorem box30328_3_gram62_run : box30328_3_gram61_left.bind (run row30328Orientation.signs 35 0x7053537075305320321053b731b7b3a5a37253207210321071a531a5a37232a05320a12053a7a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_3_gram62_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7053537075305320321053b731b7b3a5a37253207210321071a531a5a37232a05320a12053a7a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120 box30328_3_gram62_run0_eq (box30328_3_gram62_run32_eq)

def box30328_3_gram62 : Tree 12 := .close 35 0x7053537075305320321053b731b7b3a5a37253207210321071a531a5a37232a05320a12053a7a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120
private theorem box30328_3_gram62_checked : box30328_3_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram62_run (by decide +kernel)

private def box30328_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram61_right.bind (run row30328Orientation.signs 32 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a032a08650532071a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b771a5a07272a0a1b7a07272a07120a0738073a07272507230))).map Grid.toRows)
private def box30328_3_gram63_run0 : Option (Grid 12) := box30328_3_gram63_run0Rows.map Grid.ofRows
private theorem box30328_3_gram63_run0_eq : (box30328_3_gram61_right.bind (run row30328Orientation.signs 32 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a032a08650532071a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b771a5a07272a0a1b7a07272a07120a0738073a07272507230)) = box30328_3_gram63_run0 := by decide +kernel

private def box30328_3_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram63_run0.bind (run row30328Orientation.signs 30 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a0))).map Grid.toRows)
private def box30328_3_gram63_run32 : Option (Grid 12) := box30328_3_gram63_run32Rows.map Grid.ofRows
private theorem box30328_3_gram63_run32_eq : (box30328_3_gram63_run0.bind (run row30328Orientation.signs 30 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a0)) = box30328_3_gram63_run32 := by decide +kernel

private theorem box30328_3_gram63_run : box30328_3_gram61_right.bind (run row30328Orientation.signs 62 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a032a08650532071a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b771a5a07272a0a1b7a07272a07120a0738073a07272507230) = box30328_3_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a032a08650532071a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b771a5a07272a0a1b7a07272a07120a0738073a07272507230 box30328_3_gram63_run0_eq (box30328_3_gram63_run32_eq)

def box30328_3_gram63 : Tree 12 := .close 62 0x856363727632653272605320321063b853b731b7b3a571a560738653a3726372607272a05320a120321063b831b753a7b3a571a5a372a172a07272a032a08650532071a580536572a372a172a072607272a03270532053a771a5a372a07272a03270a1b771a5a07272a0a1b7a07272a07120a0738073a07272507230
private theorem box30328_3_gram63_checked : box30328_3_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram63_run (by decide +kernel)

def box30328_3_gram61 : Tree 12 := .split 3 0x3120a0522150 0 7 (133535555458154) box30328_3_gram62 box30328_3_gram63
private theorem box30328_3_gram61_checked : box30328_3_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram61_run box30328_3_gram61_left_eq box30328_3_gram61_right_eq box30328_3_gram62_checked box30328_3_gram63_checked

def box30328_3_gram57 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (86208089128671) box30328_3_gram58 box30328_3_gram61
private theorem box30328_3_gram57_checked : box30328_3_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram57_run box30328_3_gram57_left_eq box30328_3_gram57_right_eq box30328_3_gram58_checked box30328_3_gram61_checked

def box30328_3_gram47 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram48 box30328_3_gram57
private theorem box30328_3_gram47_checked : box30328_3_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram47_run box30328_3_gram47_left_eq box30328_3_gram47_right_eq box30328_3_gram48_checked box30328_3_gram57_checked

def box30328_3_gram39 : Tree 12 := .split 2 0xb0838073 0 5 (62544355963930) box30328_3_gram40 box30328_3_gram47
private theorem box30328_3_gram39_checked : box30328_3_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram39_run box30328_3_gram39_left_eq box30328_3_gram39_right_eq box30328_3_gram40_checked box30328_3_gram47_checked

private def box30328_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram38_right.bind (run row30328Orientation.signs 24 0xa2737230a32032a7a073a320a073a320a073a3723270a32072a6a073a672a372327072a6a67272a6a67272a6a6727230))).map Grid.toRows)
private def box30328_3_gram64_run0 : Option (Grid 12) := box30328_3_gram64_run0Rows.map Grid.ofRows
private theorem box30328_3_gram64_run0_eq : (box30328_3_gram38_right.bind (run row30328Orientation.signs 24 0xa2737230a32032a7a073a320a073a320a073a3723270a32072a6a073a672a372327072a6a67272a6a67272a6a6727230)) = box30328_3_gram64_run0 := by decide +kernel

private theorem box30328_3_gram64_run : box30328_3_gram38_right.bind (run row30328Orientation.signs 24 0xa2737230a32032a7a073a320a073a320a073a3723270a32072a6a073a672a372327072a6a67272a6a67272a6a6727230) = box30328_3_gram64_run0 :=
  box30328_3_gram64_run0_eq

def box30328_3_gram64 : Tree 12 := .close 24 0xa2737230a32032a7a073a320a073a320a073a3723270a32072a6a073a672a372327072a6a67272a6a67272a6a6727230
private theorem box30328_3_gram64_checked : box30328_3_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram64_run (by decide +kernel)

def box30328_3_gram38 : Tree 12 := .split 1 0x72a5 0 7 (157199288622896) box30328_3_gram39 box30328_3_gram64
private theorem box30328_3_gram38_checked : box30328_3_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram38_run box30328_3_gram38_left_eq box30328_3_gram38_right_eq box30328_3_gram39_checked box30328_3_gram64_checked

private def box30328_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75))).map Grid.toRows)
private def box30328_3_gram65_run0 : Option (Grid 12) := box30328_3_gram65_run0Rows.map Grid.ofRows
private theorem box30328_3_gram65_run0_eq : (box30328_3_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75)) = box30328_3_gram65_run0 := by decide +kernel

private theorem box30328_3_gram65_run : box30328_3_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75) = box30328_3_gram65_run0 :=
  box30328_3_gram65_run0_eq

private def box30328_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram65_run0 0 0 0 7 (157199288622896) false).map Grid.toRows)
private def box30328_3_gram65_left : Option (Grid 12) := box30328_3_gram65_leftRows.map Grid.ofRows
private theorem box30328_3_gram65_left_eq : splitChild? row30328Orientation.signs box30328_3_gram65_run0 0 0 0 7 (157199288622896) false = box30328_3_gram65_left := by decide +kernel

private def box30328_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram65_run0 0 0 0 7 (157199288622896) true).map Grid.toRows)
private def box30328_3_gram65_right : Option (Grid 12) := box30328_3_gram65_rightRows.map Grid.ofRows
private theorem box30328_3_gram65_right_eq : splitChild? row30328Orientation.signs box30328_3_gram65_run0 0 0 0 7 (157199288622896) true = box30328_3_gram65_right := by decide +kernel

private def box30328_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram65_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750))).map Grid.toRows)
private def box30328_3_gram66_run0 : Option (Grid 12) := box30328_3_gram66_run0Rows.map Grid.ofRows
private theorem box30328_3_gram66_run0_eq : (box30328_3_gram65_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750)) = box30328_3_gram66_run0 := by decide +kernel

private theorem box30328_3_gram66_run : box30328_3_gram65_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750) = box30328_3_gram66_run0 :=
  box30328_3_gram66_run0_eq

def box30328_3_gram66 : Tree 12 := .close 9 0x85735320321053b7b3a77580318080738750
private theorem box30328_3_gram66_checked : box30328_3_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram66_run (by decide +kernel)

private def box30328_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram65_right.bind (run row30328Orientation.signs 28 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a3723270a32072a6a073a672327072a6a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_3_gram67_run0 : Option (Grid 12) := box30328_3_gram67_run0Rows.map Grid.ofRows
private theorem box30328_3_gram67_run0_eq : (box30328_3_gram65_right.bind (run row30328Orientation.signs 28 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a3723270a32072a6a073a672327072a6a672a372327072a6a6727230)) = box30328_3_gram67_run0 := by decide +kernel

private theorem box30328_3_gram67_run : box30328_3_gram65_right.bind (run row30328Orientation.signs 28 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a3723270a32072a6a073a672327072a6a672a372327072a6a6727230) = box30328_3_gram67_run0 :=
  box30328_3_gram67_run0_eq

def box30328_3_gram67 : Tree 12 := .close 28 0xa270723032a7a073a320a073a320a073a3723270a32072a6a073a672a3723270a32072a6a073a672327072a6a672a372327072a6a6727230
private theorem box30328_3_gram67_checked : box30328_3_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram67_run (by decide +kernel)

def box30328_3_gram65 : Tree 12 := .split 5 0x72a68073a6b787b5ba75 0 7 (157199288622896) box30328_3_gram66 box30328_3_gram67
private theorem box30328_3_gram65_checked : box30328_3_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram65_run box30328_3_gram65_left_eq box30328_3_gram65_right_eq box30328_3_gram66_checked box30328_3_gram67_checked

def box30328_3_gram37 : Tree 12 := .split 2 0xa0737230 5 7 (-112796479525265) box30328_3_gram38 box30328_3_gram65
theorem box30328_3_gram37_checked : box30328_3_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram37_run box30328_3_gram37_left_eq box30328_3_gram37_right_eq box30328_3_gram38_checked box30328_3_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_4_gram37_run0 : Option (Grid 12) := box30328_4_gram37_run0Rows.map Grid.ofRows
private theorem box30328_4_gram37_run0_eq : (box30328_4_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_4_gram37_run0 := by decide +kernel

private theorem box30328_4_gram37_run : box30328_4_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_4_gram37_run0 :=
  box30328_4_gram37_run0_eq

private def box30328_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram37_run0 0 0 5 7 (-113348450107744) false).map Grid.toRows)
private def box30328_4_gram37_left : Option (Grid 12) := box30328_4_gram37_leftRows.map Grid.ofRows
private theorem box30328_4_gram37_left_eq : splitChild? row30328Orientation.signs box30328_4_gram37_run0 0 0 5 7 (-113348450107744) false = box30328_4_gram37_left := by decide +kernel

private def box30328_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram37_run0 0 0 5 7 (-113348450107744) true).map Grid.toRows)
private def box30328_4_gram37_right : Option (Grid 12) := box30328_4_gram37_rightRows.map Grid.ofRows
private theorem box30328_4_gram37_right_eq : splitChild? row30328Orientation.signs box30328_4_gram37_run0 0 0 5 7 (-113348450107744) true = box30328_4_gram37_right := by decide +kernel

private def box30328_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram37_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_4_gram38_run0 : Option (Grid 12) := box30328_4_gram38_run0Rows.map Grid.ofRows
private theorem box30328_4_gram38_run0_eq : (box30328_4_gram37_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_4_gram38_run0 := by decide +kernel

private theorem box30328_4_gram38_run : box30328_4_gram37_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_4_gram38_run0 :=
  box30328_4_gram38_run0_eq

private def box30328_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram38_run0 0 0 0 7 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram38_left : Option (Grid 12) := box30328_4_gram38_leftRows.map Grid.ofRows
private theorem box30328_4_gram38_left_eq : splitChild? row30328Orientation.signs box30328_4_gram38_run0 0 0 0 7 (157471987160355) false = box30328_4_gram38_left := by decide +kernel

private def box30328_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram38_run0 0 0 0 7 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram38_right : Option (Grid 12) := box30328_4_gram38_rightRows.map Grid.ofRows
private theorem box30328_4_gram38_right_eq : splitChild? row30328Orientation.signs box30328_4_gram38_run0 0 0 0 7 (157471987160355) true = box30328_4_gram38_right := by decide +kernel

private def box30328_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram38_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_4_gram39_run0 : Option (Grid 12) := box30328_4_gram39_run0Rows.map Grid.ofRows
private theorem box30328_4_gram39_run0_eq : (box30328_4_gram38_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_4_gram39_run0 := by decide +kernel

private theorem box30328_4_gram39_run : box30328_4_gram38_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_4_gram39_run0 :=
  box30328_4_gram39_run0_eq

private def box30328_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram39_run0 0 0 0 5 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram39_left : Option (Grid 12) := box30328_4_gram39_leftRows.map Grid.ofRows
private theorem box30328_4_gram39_left_eq : splitChild? row30328Orientation.signs box30328_4_gram39_run0 0 0 0 5 (62993015669375) false = box30328_4_gram39_left := by decide +kernel

private def box30328_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram39_run0 0 0 0 5 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram39_right : Option (Grid 12) := box30328_4_gram39_rightRows.map Grid.ofRows
private theorem box30328_4_gram39_right_eq : splitChild? row30328Orientation.signs box30328_4_gram39_run0 0 0 0 5 (62993015669375) true = box30328_4_gram39_right := by decide +kernel

private def box30328_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram39_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_4_gram40_run0 : Option (Grid 12) := box30328_4_gram40_run0Rows.map Grid.ofRows
private theorem box30328_4_gram40_run0_eq : (box30328_4_gram39_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_4_gram40_run0 := by decide +kernel

private theorem box30328_4_gram40_run : box30328_4_gram39_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_4_gram40_run0 :=
  box30328_4_gram40_run0_eq

private def box30328_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram40_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram40_left : Option (Grid 12) := box30328_4_gram40_leftRows.map Grid.ofRows
private theorem box30328_4_gram40_left_eq : splitChild? row30328Orientation.signs box30328_4_gram40_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram40_left := by decide +kernel

private def box30328_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram40_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram40_right : Option (Grid 12) := box30328_4_gram40_rightRows.map Grid.ofRows
private theorem box30328_4_gram40_right_eq : splitChild? row30328Orientation.signs box30328_4_gram40_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram40_right := by decide +kernel

private def box30328_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram40_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150b2a5ba7550212150))).map Grid.toRows)
private def box30328_4_gram41_run0 : Option (Grid 12) := box30328_4_gram41_run0Rows.map Grid.ofRows
private theorem box30328_4_gram41_run0_eq : (box30328_4_gram40_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150b2a5ba7550212150)) = box30328_4_gram41_run0 := by decide +kernel

private theorem box30328_4_gram41_run : box30328_4_gram40_left.bind (run row30328Orientation.signs 10 0x502121505021215050212150b2a5ba7550212150) = box30328_4_gram41_run0 :=
  box30328_4_gram41_run0_eq

private def box30328_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram41_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram41_left : Option (Grid 12) := box30328_4_gram41_leftRows.map Grid.ofRows
private theorem box30328_4_gram41_left_eq : splitChild? row30328Orientation.signs box30328_4_gram41_run0 0 0 0 7 (133852244287610) false = box30328_4_gram41_left := by decide +kernel

private def box30328_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram41_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram41_right : Option (Grid 12) := box30328_4_gram41_rightRows.map Grid.ofRows
private theorem box30328_4_gram41_right_eq : splitChild? row30328Orientation.signs box30328_4_gram41_run0 0 0 0 7 (133852244287610) true = box30328_4_gram41_right := by decide +kernel

private def box30328_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram41_left.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5a132b3a0ba5071203120b3a7b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_4_gram42_run0 : Option (Grid 12) := box30328_4_gram42_run0Rows.map Grid.ofRows
private theorem box30328_4_gram42_run0_eq : (box30328_4_gram41_left.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5a132b3a0ba5071203120b3a7b073b3a2a372a07232707250)) = box30328_4_gram42_run0 := by decide +kernel

private theorem box30328_4_gram42_run : box30328_4_gram41_left.bind (run row30328Orientation.signs 19 0x315053203120321053b731b771a5a132b3a0ba5071203120b3a7b073b3a2a372a07232707250) = box30328_4_gram42_run0 :=
  box30328_4_gram42_run0_eq

def box30328_4_gram42 : Tree 12 := .close 19 0x315053203120321053b731b771a5a132b3a0ba5071203120b3a7b073b3a2a372a07232707250
private theorem box30328_4_gram42_checked : box30328_4_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram42_run (by decide +kernel)

private def box30328_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram41_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a071203120b073a073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_4_gram43_run0 : Option (Grid 12) := box30328_4_gram43_run0Rows.map Grid.ofRows
private theorem box30328_4_gram43_run0_eq : (box30328_4_gram41_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a071203120b073a073b3a2a372a072327072507230)) = box30328_4_gram43_run0 := by decide +kernel

private theorem box30328_4_gram43_run : box30328_4_gram41_right.bind (run row30328Orientation.signs 17 0x5320321053b731b771a5a132b3a071203120b073a073b3a2a372a072327072507230) = box30328_4_gram43_run0 :=
  box30328_4_gram43_run0_eq

def box30328_4_gram43 : Tree 12 := .close 17 0x5320321053b731b771a5a132b3a071203120b073a073b3a2a372a072327072507230
private theorem box30328_4_gram43_checked : box30328_4_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram43_run (by decide +kernel)

def box30328_4_gram41 : Tree 12 := .split 10 0x502121505021215050212150b2a5ba7550212150 0 7 (133852244287610) box30328_4_gram42 box30328_4_gram43
private theorem box30328_4_gram41_checked : box30328_4_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram41_run box30328_4_gram41_left_eq box30328_4_gram41_right_eq box30328_4_gram42_checked box30328_4_gram43_checked

private def box30328_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram40_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150))).map Grid.toRows)
private def box30328_4_gram44_run0 : Option (Grid 12) := box30328_4_gram44_run0Rows.map Grid.ofRows
private theorem box30328_4_gram44_run0_eq : (box30328_4_gram40_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150)) = box30328_4_gram44_run0 := by decide +kernel

private theorem box30328_4_gram44_run : box30328_4_gram40_right.bind (run row30328Orientation.signs 6 0x502121505021215050212150) = box30328_4_gram44_run0 :=
  box30328_4_gram44_run0_eq

private def box30328_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram44_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram44_left : Option (Grid 12) := box30328_4_gram44_leftRows.map Grid.ofRows
private theorem box30328_4_gram44_left_eq : splitChild? row30328Orientation.signs box30328_4_gram44_run0 0 0 0 7 (133852244287610) false = box30328_4_gram44_left := by decide +kernel

private def box30328_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram44_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram44_right : Option (Grid 12) := box30328_4_gram44_rightRows.map Grid.ofRows
private theorem box30328_4_gram44_right_eq : splitChild? row30328Orientation.signs box30328_4_gram44_run0 0 0 0 7 (133852244287610) true = box30328_4_gram44_right := by decide +kernel

private def box30328_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_4_gram45_run0 : Option (Grid 12) := box30328_4_gram45_run0Rows.map Grid.ofRows
private theorem box30328_4_gram45_run0_eq : (box30328_4_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_4_gram45_run0 := by decide +kernel

private theorem box30328_4_gram45_run : box30328_4_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_4_gram45_run0 :=
  box30328_4_gram45_run0_eq

def box30328_4_gram45 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_4_gram45_checked : box30328_4_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram45_run (by decide +kernel)

private def box30328_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_4_gram46_run0 : Option (Grid 12) := box30328_4_gram46_run0Rows.map Grid.ofRows
private theorem box30328_4_gram46_run0_eq : (box30328_4_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230)) = box30328_4_gram46_run0 := by decide +kernel

private theorem box30328_4_gram46_run : box30328_4_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230) = box30328_4_gram46_run0 :=
  box30328_4_gram46_run0_eq

def box30328_4_gram46 : Tree 12 := .close 8 0x7530532053a732a7a372327072507230
private theorem box30328_4_gram46_checked : box30328_4_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram46_run (by decide +kernel)

def box30328_4_gram44 : Tree 12 := .split 6 0x502121505021215050212150 0 7 (133852244287610) box30328_4_gram45 box30328_4_gram46
private theorem box30328_4_gram44_checked : box30328_4_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram44_run box30328_4_gram44_left_eq box30328_4_gram44_right_eq box30328_4_gram45_checked box30328_4_gram46_checked

def box30328_4_gram40 : Tree 12 := .split 1 0xb051 5 7 (-159029961506795) box30328_4_gram41 box30328_4_gram44
private theorem box30328_4_gram40_checked : box30328_4_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram40_run box30328_4_gram40_left_eq box30328_4_gram40_right_eq box30328_4_gram41_checked box30328_4_gram44_checked

private theorem box30328_4_gram47_run : box30328_4_gram39_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram39_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram39_right

private def box30328_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram39_right 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram47_left : Option (Grid 12) := box30328_4_gram47_leftRows.map Grid.ofRows
private theorem box30328_4_gram47_left_eq : splitChild? row30328Orientation.signs box30328_4_gram39_right 0 0 5 7 (-159029961506795) false = box30328_4_gram47_left := by decide +kernel

private def box30328_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram39_right 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram47_right : Option (Grid 12) := box30328_4_gram47_rightRows.map Grid.ofRows
private theorem box30328_4_gram47_right_eq : splitChild? row30328Orientation.signs box30328_4_gram39_right 0 0 5 7 (-159029961506795) true = box30328_4_gram47_right := by decide +kernel

private def box30328_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_4_gram48_run0 : Option (Grid 12) := box30328_4_gram48_run0Rows.map Grid.ofRows
private theorem box30328_4_gram48_run0_eq : (box30328_4_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_4_gram48_run0 := by decide +kernel

private theorem box30328_4_gram48_run : box30328_4_gram47_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_4_gram48_run0 :=
  box30328_4_gram48_run0_eq

private def box30328_4_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram48_run0 0 0 0 5 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram48_left : Option (Grid 12) := box30328_4_gram48_leftRows.map Grid.ofRows
private theorem box30328_4_gram48_left_eq : splitChild? row30328Orientation.signs box30328_4_gram48_run0 0 0 0 5 (86612758542120) false = box30328_4_gram48_left := by decide +kernel

private def box30328_4_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram48_run0 0 0 0 5 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram48_right : Option (Grid 12) := box30328_4_gram48_rightRows.map Grid.ofRows
private theorem box30328_4_gram48_right_eq : splitChild? row30328Orientation.signs box30328_4_gram48_run0 0 0 0 5 (86612758542120) true = box30328_4_gram48_right := by decide +kernel

private def box30328_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_4_gram49_run0 : Option (Grid 12) := box30328_4_gram49_run0Rows.map Grid.ofRows
private theorem box30328_4_gram49_run0_eq : (box30328_4_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_4_gram49_run0 := by decide +kernel

private theorem box30328_4_gram49_run : box30328_4_gram48_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_4_gram49_run0 :=
  box30328_4_gram49_run0_eq

private def box30328_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram49_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram49_left : Option (Grid 12) := box30328_4_gram49_leftRows.map Grid.ofRows
private theorem box30328_4_gram49_left_eq : splitChild? row30328Orientation.signs box30328_4_gram49_run0 0 0 0 7 (133852244287610) false = box30328_4_gram49_left := by decide +kernel

private def box30328_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram49_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram49_right : Option (Grid 12) := box30328_4_gram49_rightRows.map Grid.ofRows
private theorem box30328_4_gram49_right_eq : splitChild? row30328Orientation.signs box30328_4_gram49_run0 0 0 0 7 (133852244287610) true = box30328_4_gram49_right := by decide +kernel

private def box30328_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram49_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072))).map Grid.toRows)
private def box30328_4_gram50_run0 : Option (Grid 12) := box30328_4_gram50_run0Rows.map Grid.ofRows
private theorem box30328_4_gram50_run0_eq : (box30328_4_gram49_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072)) = box30328_4_gram50_run0 := by decide +kernel

private theorem box30328_4_gram50_run : box30328_4_gram49_left.bind (run row30328Orientation.signs 5 0xa07272a0a07272a0a072) = box30328_4_gram50_run0 :=
  box30328_4_gram50_run0_eq

private def box30328_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram50_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram50_left : Option (Grid 12) := box30328_4_gram50_leftRows.map Grid.ofRows
private theorem box30328_4_gram50_left_eq : splitChild? row30328Orientation.signs box30328_4_gram50_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram50_left := by decide +kernel

private def box30328_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram50_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram50_right : Option (Grid 12) := box30328_4_gram50_rightRows.map Grid.ofRows
private theorem box30328_4_gram50_right_eq : splitChild? row30328Orientation.signs box30328_4_gram50_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram50_right := by decide +kernel

private def box30328_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram50_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b772b531a58653a3726372b35265b0a1b0b25053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270))).map Grid.toRows)
private def box30328_4_gram51_run0 : Option (Grid 12) := box30328_4_gram51_run0Rows.map Grid.ofRows
private theorem box30328_4_gram51_run0_eq : (box30328_4_gram50_left.bind (run row30328Orientation.signs 32 0x86536372763265325320321063b853b772b531a58653a3726372b35265b0a1b0b25053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270)) = box30328_4_gram51_run0 := by decide +kernel

private def box30328_4_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram51_run0.bind (run row30328Orientation.signs 9 0x86536372763265325320321063b853b772b5))).map Grid.toRows)
private def box30328_4_gram51_run32 : Option (Grid 12) := box30328_4_gram51_run32Rows.map Grid.ofRows
private theorem box30328_4_gram51_run32_eq : (box30328_4_gram51_run0.bind (run row30328Orientation.signs 9 0x86536372763265325320321063b853b772b5)) = box30328_4_gram51_run32 := by decide +kernel

private theorem box30328_4_gram51_run : box30328_4_gram50_left.bind (run row30328Orientation.signs 41 0x86536372763265325320321063b853b772b531a58653a3726372b35265b0a1b0b25053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270) = box30328_4_gram51_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x86536372763265325320321063b853b772b531a58653a3726372b35265b0a1b0b25053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270 box30328_4_gram51_run0_eq (box30328_4_gram51_run32_eq)

def box30328_4_gram51 : Tree 12 := .close 41 0x86536372763265325320321063b853b772b531a58653a3726372b35265b0a1b0b25053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba7560723270
private theorem box30328_4_gram51_checked : box30328_4_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram51_run (by decide +kernel)

private def box30328_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram50_right.bind (run row30328Orientation.signs 32 0x53705320321053b731b770b5b3a5b075b073a372b352b0525320b210321053b731b771a5b073b3a2a37272a03210a1b731b771a5b3a2a372a05172a0327071203120a1b5b2a5ba75a07272a03270))).map Grid.toRows)
private def box30328_4_gram52_run0 : Option (Grid 12) := box30328_4_gram52_run0Rows.map Grid.ofRows
private theorem box30328_4_gram52_run0_eq : (box30328_4_gram50_right.bind (run row30328Orientation.signs 32 0x53705320321053b731b770b5b3a5b075b073a372b352b0525320b210321053b731b771a5b073b3a2a37272a03210a1b731b771a5b3a2a372a05172a0327071203120a1b5b2a5ba75a07272a03270)) = box30328_4_gram52_run0 := by decide +kernel

private def box30328_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram52_run0.bind (run row30328Orientation.signs 7 0x53705320321053b731b770b5b3a5))).map Grid.toRows)
private def box30328_4_gram52_run32 : Option (Grid 12) := box30328_4_gram52_run32Rows.map Grid.ofRows
private theorem box30328_4_gram52_run32_eq : (box30328_4_gram52_run0.bind (run row30328Orientation.signs 7 0x53705320321053b731b770b5b3a5)) = box30328_4_gram52_run32 := by decide +kernel

private theorem box30328_4_gram52_run : box30328_4_gram50_right.bind (run row30328Orientation.signs 39 0x53705320321053b731b770b5b3a5b075b073a372b352b0525320b210321053b731b771a5b073b3a2a37272a03210a1b731b771a5b3a2a372a05172a0327071203120a1b5b2a5ba75a07272a03270) = box30328_4_gram52_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x53705320321053b731b770b5b3a5b075b073a372b352b0525320b210321053b731b771a5b073b3a2a37272a03210a1b731b771a5b3a2a372a05172a0327071203120a1b5b2a5ba75a07272a03270 box30328_4_gram52_run0_eq (box30328_4_gram52_run32_eq)

def box30328_4_gram52 : Tree 12 := .close 39 0x53705320321053b731b770b5b3a5b075b073a372b352b0525320b210321053b731b771a5b073b3a2a37272a03210a1b731b771a5b3a2a372a05172a0327071203120a1b5b2a5ba75a07272a03270
private theorem box30328_4_gram52_checked : box30328_4_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram52_run (by decide +kernel)

def box30328_4_gram50 : Tree 12 := .split 5 0xa07272a0a07272a0a072 5 7 (-181870717206320) box30328_4_gram51 box30328_4_gram52
private theorem box30328_4_gram50_checked : box30328_4_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram50_run box30328_4_gram50_left_eq box30328_4_gram50_right_eq box30328_4_gram51_checked box30328_4_gram52_checked

private def box30328_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram49_right.bind (run row30328Orientation.signs 32 0x763063b86072b3a072608650652060736072b05272a0b21063b8b0736572a372a072b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_4_gram53_run0 : Option (Grid 12) := box30328_4_gram53_run0Rows.map Grid.ofRows
private theorem box30328_4_gram53_run0_eq : (box30328_4_gram49_right.bind (run row30328Orientation.signs 32 0x763063b86072b3a072608650652060736072b05272a0b21063b8b0736572a372a072b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_4_gram53_run0 := by decide +kernel

private theorem box30328_4_gram53_run : box30328_4_gram49_right.bind (run row30328Orientation.signs 32 0x763063b86072b3a072608650652060736072b05272a0b21063b8b0736572a372a072b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_4_gram53_run0 :=
  box30328_4_gram53_run0_eq

def box30328_4_gram53 : Tree 12 := .close 32 0x763063b86072b3a072608650652060736072b05272a0b21063b8b0736572a372a072b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_4_gram53_checked : box30328_4_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram53_run (by decide +kernel)

def box30328_4_gram49 : Tree 12 := .split 2 0xb0522150 0 7 (133852244287610) box30328_4_gram50 box30328_4_gram53
private theorem box30328_4_gram49_checked : box30328_4_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram49_run box30328_4_gram49_left_eq box30328_4_gram49_right_eq box30328_4_gram50_checked box30328_4_gram53_checked

private def box30328_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_4_gram54_run0 : Option (Grid 12) := box30328_4_gram54_run0Rows.map Grid.ofRows
private theorem box30328_4_gram54_run0_eq : (box30328_4_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_4_gram54_run0 := by decide +kernel

private theorem box30328_4_gram54_run : box30328_4_gram48_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_4_gram54_run0 :=
  box30328_4_gram54_run0_eq

private def box30328_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram54_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram54_left : Option (Grid 12) := box30328_4_gram54_leftRows.map Grid.ofRows
private theorem box30328_4_gram54_left_eq : splitChild? row30328Orientation.signs box30328_4_gram54_run0 0 0 0 7 (133852244287610) false = box30328_4_gram54_left := by decide +kernel

private def box30328_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram54_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram54_right : Option (Grid 12) := box30328_4_gram54_rightRows.map Grid.ofRows
private theorem box30328_4_gram54_right_eq : splitChild? row30328Orientation.signs box30328_4_gram54_run0 0 0 0 7 (133852244287610) true = box30328_4_gram54_right := by decide +kernel

private def box30328_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram54_left.bind (run row30328Orientation.signs 32 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270a120b210b073a072a05172a0a120b376a072a05172a06370a120a0726072a05172a0a120a07272a0a072a05172a0a120a07272a0a07272a06372a07232707120))).map Grid.toRows)
private def box30328_4_gram55_run0 : Option (Grid 12) := box30328_4_gram55_run0Rows.map Grid.ofRows
private theorem box30328_4_gram55_run0_eq : (box30328_4_gram54_left.bind (run row30328Orientation.signs 32 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270a120b210b073a072a05172a0a120b376a072a05172a06370a120a0726072a05172a0a120a07272a0a072a05172a0a120a07272a0a07272a06372a07232707120)) = box30328_4_gram55_run0 := by decide +kernel

private def box30328_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram55_run0.bind (run row30328Orientation.signs 32 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270))).map Grid.toRows)
private def box30328_4_gram55_run32 : Option (Grid 12) := box30328_4_gram55_run32Rows.map Grid.ofRows
private theorem box30328_4_gram55_run32_eq : (box30328_4_gram55_run0.bind (run row30328Orientation.signs 32 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270)) = box30328_4_gram55_run32 := by decide +kernel

private def box30328_4_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram55_run32.bind (run row30328Orientation.signs 1 0x31b7))).map Grid.toRows)
private def box30328_4_gram55_run64 : Option (Grid 12) := box30328_4_gram55_run64Rows.map Grid.ofRows
private theorem box30328_4_gram55_run64_eq : (box30328_4_gram55_run32.bind (run row30328Orientation.signs 1 0x31b7)) = box30328_4_gram55_run64 := by decide +kernel

private theorem box30328_4_gram55_run : box30328_4_gram54_left.bind (run row30328Orientation.signs 65 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270a120b210b073a072a05172a0a120b376a072a05172a06370a120a0726072a05172a0a120a07272a0a072a05172a0a120a07272a0a07272a06372a07232707120) = box30328_4_gram55_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270a120b210b073a072a05172a0a120b376a072a05172a06370a120a0726072a05172a0a120a07272a0a072a05172a0a120a07272a0a07272a06372a07232707120 box30328_4_gram55_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270 box30328_4_gram55_run32_eq (box30328_4_gram55_run64_eq))

private def box30328_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram55_run64 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram55_left : Option (Grid 12) := box30328_4_gram55_leftRows.map Grid.ofRows
private theorem box30328_4_gram55_left_eq : splitChild? row30328Orientation.signs box30328_4_gram55_run64 0 0 5 7 (-181870717206320) false = box30328_4_gram55_left := by decide +kernel

private def box30328_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram55_run64 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram55_right : Option (Grid 12) := box30328_4_gram55_rightRows.map Grid.ofRows
private theorem box30328_4_gram55_right_eq : splitChild? row30328Orientation.signs box30328_4_gram55_run64 0 0 5 7 (-181870717206320) true = box30328_4_gram55_right := by decide +kernel

private def box30328_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram55_left.bind (run row30328Orientation.signs 25 0x7632723063b8327672b5638565838653637265b05320b210321063b853b731b772b571a5b0736072a1b0b3708650b310b210))).map Grid.toRows)
private def box30328_4_gram56_run0 : Option (Grid 12) := box30328_4_gram56_run0Rows.map Grid.ofRows
private theorem box30328_4_gram56_run0_eq : (box30328_4_gram55_left.bind (run row30328Orientation.signs 25 0x7632723063b8327672b5638565838653637265b05320b210321063b853b731b772b571a5b0736072a1b0b3708650b310b210)) = box30328_4_gram56_run0 := by decide +kernel

private theorem box30328_4_gram56_run : box30328_4_gram55_left.bind (run row30328Orientation.signs 25 0x7632723063b8327672b5638565838653637265b05320b210321063b853b731b772b571a5b0736072a1b0b3708650b310b210) = box30328_4_gram56_run0 :=
  box30328_4_gram56_run0_eq

def box30328_4_gram56 : Tree 12 := .close 25 0x7632723063b8327672b5638565838653637265b05320b210321063b853b731b772b571a5b0736072a1b0b3708650b310b210
private theorem box30328_4_gram56_checked : box30328_4_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram56_run (by decide +kernel)

private def box30328_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram55_right.bind (run row30328Orientation.signs 20 0x327672b56385b26565838653637265b05320321063b853b731b772b571a5b073b3708650b310b210))).map Grid.toRows)
private def box30328_4_gram57_run0 : Option (Grid 12) := box30328_4_gram57_run0Rows.map Grid.ofRows
private theorem box30328_4_gram57_run0_eq : (box30328_4_gram55_right.bind (run row30328Orientation.signs 20 0x327672b56385b26565838653637265b05320321063b853b731b772b571a5b073b3708650b310b210)) = box30328_4_gram57_run0 := by decide +kernel

private theorem box30328_4_gram57_run : box30328_4_gram55_right.bind (run row30328Orientation.signs 20 0x327672b56385b26565838653637265b05320321063b853b731b772b571a5b073b3708650b310b210) = box30328_4_gram57_run0 :=
  box30328_4_gram57_run0_eq

def box30328_4_gram57 : Tree 12 := .close 20 0x327672b56385b26565838653637265b05320321063b853b731b772b571a5b073b3708650b310b210
private theorem box30328_4_gram57_checked : box30328_4_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram57_run (by decide +kernel)

def box30328_4_gram55 : Tree 12 := .split 65 0x31b772b571a5b0736072b3a072a0a120b210b0736572a372a072b052a051b3a072a032a0a120b210b073a372a072a051b3a072a0a120a372a072b052a05172a03270a120b210b073a072a05172a0a120b376a072a05172a06370a120a0726072a05172a0a120a07272a0a072a05172a0a120a07272a0a07272a06372a07232707120 5 7 (-181870717206320) box30328_4_gram56 box30328_4_gram57
private theorem box30328_4_gram55_checked : box30328_4_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram54_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram55_run box30328_4_gram55_left_eq box30328_4_gram55_right_eq box30328_4_gram56_checked box30328_4_gram57_checked

private def box30328_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram54_right.bind (run row30328Orientation.signs 32 0x763063b886b0b3a086506520b0736073b0526052b3a0b21063b8b0736572a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_4_gram58_run0 : Option (Grid 12) := box30328_4_gram58_run0Rows.map Grid.ofRows
private theorem box30328_4_gram58_run0_eq : (box30328_4_gram54_right.bind (run row30328Orientation.signs 32 0x763063b886b0b3a086506520b0736073b0526052b3a0b21063b8b0736572a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_4_gram58_run0 := by decide +kernel

private def box30328_4_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram58_run0.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_4_gram58_run32 : Option (Grid 12) := box30328_4_gram58_run32Rows.map Grid.ofRows
private theorem box30328_4_gram58_run32_eq : (box30328_4_gram58_run0.bind (run row30328Orientation.signs 1 0x7630)) = box30328_4_gram58_run32 := by decide +kernel

private theorem box30328_4_gram58_run : box30328_4_gram54_right.bind (run row30328Orientation.signs 33 0x763063b886b0b3a086506520b0736073b0526052b3a0b21063b8b0736572a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_4_gram58_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x763063b886b0b3a086506520b0736073b0526052b3a0b21063b8b0736572a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_4_gram58_run0_eq (box30328_4_gram58_run32_eq)

def box30328_4_gram58 : Tree 12 := .close 33 0x763063b886b0b3a086506520b0736073b0526052b3a0b21063b8b0736572a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_4_gram58_checked : box30328_4_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram58_run (by decide +kernel)

def box30328_4_gram54 : Tree 12 := .split 3 0x3120b0522150 0 7 (133852244287610) box30328_4_gram55 box30328_4_gram58
private theorem box30328_4_gram54_checked : box30328_4_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram48_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram54_run box30328_4_gram54_left_eq box30328_4_gram54_right_eq box30328_4_gram55_checked box30328_4_gram58_checked

def box30328_4_gram48 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (86612758542120) box30328_4_gram49 box30328_4_gram54
private theorem box30328_4_gram48_checked : box30328_4_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram47_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram48_run box30328_4_gram48_left_eq box30328_4_gram48_right_eq box30328_4_gram49_checked box30328_4_gram54_checked

private def box30328_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_4_gram59_run0 : Option (Grid 12) := box30328_4_gram59_run0Rows.map Grid.ofRows
private theorem box30328_4_gram59_run0_eq : (box30328_4_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_4_gram59_run0 := by decide +kernel

private theorem box30328_4_gram59_run : box30328_4_gram47_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_4_gram59_run0 :=
  box30328_4_gram59_run0_eq

private def box30328_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram59_run0 0 0 0 5 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram59_left : Option (Grid 12) := box30328_4_gram59_leftRows.map Grid.ofRows
private theorem box30328_4_gram59_left_eq : splitChild? row30328Orientation.signs box30328_4_gram59_run0 0 0 0 5 (86612758542120) false = box30328_4_gram59_left := by decide +kernel

private def box30328_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram59_run0 0 0 0 5 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram59_right : Option (Grid 12) := box30328_4_gram59_rightRows.map Grid.ofRows
private theorem box30328_4_gram59_right_eq : splitChild? row30328Orientation.signs box30328_4_gram59_run0 0 0 0 5 (86612758542120) true = box30328_4_gram59_right := by decide +kernel

private def box30328_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram59_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_4_gram60_run0 : Option (Grid 12) := box30328_4_gram60_run0Rows.map Grid.ofRows
private theorem box30328_4_gram60_run0_eq : (box30328_4_gram59_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_4_gram60_run0 := by decide +kernel

private theorem box30328_4_gram60_run : box30328_4_gram59_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_4_gram60_run0 :=
  box30328_4_gram60_run0_eq

private def box30328_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram60_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram60_left : Option (Grid 12) := box30328_4_gram60_leftRows.map Grid.ofRows
private theorem box30328_4_gram60_left_eq : splitChild? row30328Orientation.signs box30328_4_gram60_run0 0 0 0 7 (133852244287610) false = box30328_4_gram60_left := by decide +kernel

private def box30328_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram60_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram60_right : Option (Grid 12) := box30328_4_gram60_rightRows.map Grid.ofRows
private theorem box30328_4_gram60_right_eq : splitChild? row30328Orientation.signs box30328_4_gram60_run0 0 0 0 7 (133852244287610) true = box30328_4_gram60_right := by decide +kernel

private def box30328_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram60_left.bind (run row30328Orientation.signs 32 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_4_gram61_run0 : Option (Grid 12) := box30328_4_gram61_run0Rows.map Grid.ofRows
private theorem box30328_4_gram61_run0_eq : (box30328_4_gram60_left.bind (run row30328Orientation.signs 32 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0a07272a0)) = box30328_4_gram61_run0 := by decide +kernel

private def box30328_4_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram61_run0.bind (run row30328Orientation.signs 2 0x75305320))).map Grid.toRows)
private def box30328_4_gram61_run32 : Option (Grid 12) := box30328_4_gram61_run32Rows.map Grid.ofRows
private theorem box30328_4_gram61_run32_eq : (box30328_4_gram61_run0.bind (run row30328Orientation.signs 2 0x75305320)) = box30328_4_gram61_run32 := by decide +kernel

private theorem box30328_4_gram61_run : box30328_4_gram60_left.bind (run row30328Orientation.signs 34 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0a07272a0) = box30328_4_gram61_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0a07272a0 box30328_4_gram61_run0_eq (box30328_4_gram61_run32_eq)

def box30328_4_gram61 : Tree 12 := .close 34 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0a07272a0
private theorem box30328_4_gram61_checked : box30328_4_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram61_run (by decide +kernel)

private def box30328_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram60_right.bind (run row30328Orientation.signs 32 0x537075305320321053b731b7b3a5a37272a05320321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230))).map Grid.toRows)
private def box30328_4_gram62_run0 : Option (Grid 12) := box30328_4_gram62_run0Rows.map Grid.ofRows
private theorem box30328_4_gram62_run0_eq : (box30328_4_gram60_right.bind (run row30328Orientation.signs 32 0x537075305320321053b731b7b3a5a37272a05320321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230)) = box30328_4_gram62_run0 := by decide +kernel

private def box30328_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram62_run0.bind (run row30328Orientation.signs 5 0x537075305320321053b7))).map Grid.toRows)
private def box30328_4_gram62_run32 : Option (Grid 12) := box30328_4_gram62_run32Rows.map Grid.ofRows
private theorem box30328_4_gram62_run32_eq : (box30328_4_gram62_run0.bind (run row30328Orientation.signs 5 0x537075305320321053b7)) = box30328_4_gram62_run32 := by decide +kernel

private theorem box30328_4_gram62_run : box30328_4_gram60_right.bind (run row30328Orientation.signs 37 0x537075305320321053b731b7b3a5a37272a05320321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230) = box30328_4_gram62_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x537075305320321053b731b7b3a5a37272a05320321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230 box30328_4_gram62_run0_eq (box30328_4_gram62_run32_eq)

def box30328_4_gram62 : Tree 12 := .close 37 0x537075305320321053b731b7b3a5a37272a05320321053b731b7b3a571a5a372a07272a03270532071203120a1b753a771a5a372a07272a032707120a1b7a07272a07120a07372507230
private theorem box30328_4_gram62_checked : box30328_4_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram62_run (by decide +kernel)

def box30328_4_gram60 : Tree 12 := .split 1 0x2150 0 7 (133852244287610) box30328_4_gram61 box30328_4_gram62
private theorem box30328_4_gram60_checked : box30328_4_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram60_run box30328_4_gram60_left_eq box30328_4_gram60_right_eq box30328_4_gram61_checked box30328_4_gram62_checked

private def box30328_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram59_right.bind (run row30328Orientation.signs 4 0x72a03120a0b52150))).map Grid.toRows)
private def box30328_4_gram63_run0 : Option (Grid 12) := box30328_4_gram63_run0Rows.map Grid.ofRows
private theorem box30328_4_gram63_run0_eq : (box30328_4_gram59_right.bind (run row30328Orientation.signs 4 0x72a03120a0b52150)) = box30328_4_gram63_run0 := by decide +kernel

private theorem box30328_4_gram63_run : box30328_4_gram59_right.bind (run row30328Orientation.signs 4 0x72a03120a0b52150) = box30328_4_gram63_run0 :=
  box30328_4_gram63_run0_eq

private def box30328_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram63_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram63_left : Option (Grid 12) := box30328_4_gram63_leftRows.map Grid.ofRows
private theorem box30328_4_gram63_left_eq : splitChild? row30328Orientation.signs box30328_4_gram63_run0 0 0 0 7 (133852244287610) false = box30328_4_gram63_left := by decide +kernel

private def box30328_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram63_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram63_right : Option (Grid 12) := box30328_4_gram63_rightRows.map Grid.ofRows
private theorem box30328_4_gram63_right_eq : splitChild? row30328Orientation.signs box30328_4_gram63_run0 0 0 0 7 (133852244287610) true = box30328_4_gram63_right := by decide +kernel

private def box30328_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram63_left.bind (run row30328Orientation.signs 32 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a37282305320a120321031b7b3a5a372a07232a05320721053a771a5a372a05132a0a120a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_4_gram64_run0 : Option (Grid 12) := box30328_4_gram64_run0Rows.map Grid.ofRows
private theorem box30328_4_gram64_run0_eq : (box30328_4_gram63_left.bind (run row30328Orientation.signs 32 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a37282305320a120321031b7b3a5a372a07232a05320721053a771a5a372a05132a0a120a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_4_gram64_run0 := by decide +kernel

private def box30328_4_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram64_run0.bind (run row30328Orientation.signs 18 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a3728230))).map Grid.toRows)
private def box30328_4_gram64_run32 : Option (Grid 12) := box30328_4_gram64_run32Rows.map Grid.ofRows
private theorem box30328_4_gram64_run32_eq : (box30328_4_gram64_run0.bind (run row30328Orientation.signs 18 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a3728230)) = box30328_4_gram64_run32 := by decide +kernel

private theorem box30328_4_gram64_run : box30328_4_gram63_left.bind (run row30328Orientation.signs 50 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a37282305320a120321031b7b3a5a372a07232a05320721053a771a5a372a05132a0a120a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_4_gram64_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a37282305320a120321031b7b3a5a372a07232a05320721053a771a5a372a05132a0a120a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120 box30328_4_gram64_run0_eq (box30328_4_gram64_run32_eq)

def box30328_4_gram64 : Tree 12 := .close 50 0x82b68276867587538253725353705320b2107210321053b731b7b3a571a5b073a37282305320a120321031b7b3a5a372a07232a05320721053a771a5a372a05132a0a120a372a0723270721071a5a05172a0a1b771a5a07272a07120a1b7a07272a07120
private theorem box30328_4_gram64_checked : box30328_4_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram64_run (by decide +kernel)

private def box30328_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram63_right.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a032708650532053a771a580536572a372a172a072607272a0327053a771a5a372a07272a032705320a1b771a5a07272a0a1b76372a07272a07120a073807332707230))).map Grid.toRows)
private def box30328_4_gram65_run0 : Option (Grid 12) := box30328_4_gram65_run0Rows.map Grid.ofRows
private theorem box30328_4_gram65_run0_eq : (box30328_4_gram63_right.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a032708650532053a771a580536572a372a172a072607272a0327053a771a5a372a07272a032705320a1b771a5a07272a0a1b76372a07272a07120a073807332707230)) = box30328_4_gram65_run0 := by decide +kernel

private def box30328_4_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram65_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a03270))).map Grid.toRows)
private def box30328_4_gram65_run32 : Option (Grid 12) := box30328_4_gram65_run32Rows.map Grid.ofRows
private theorem box30328_4_gram65_run32_eq : (box30328_4_gram65_run0.bind (run row30328Orientation.signs 32 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a03270)) = box30328_4_gram65_run32 := by decide +kernel

private def box30328_4_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram65_run32.bind (run row30328Orientation.signs 2 0x763063b8))).map Grid.toRows)
private def box30328_4_gram65_run64 : Option (Grid 12) := box30328_4_gram65_run64Rows.map Grid.ofRows
private theorem box30328_4_gram65_run64_eq : (box30328_4_gram65_run32.bind (run row30328Orientation.signs 2 0x763063b8)) = box30328_4_gram65_run64 := by decide +kernel

private theorem box30328_4_gram65_run : box30328_4_gram63_right.bind (run row30328Orientation.signs 66 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a032708650532053a771a580536572a372a172a072607272a0327053a771a5a372a07272a032705320a1b771a5a07272a0a1b76372a07272a07120a073807332707230) = box30328_4_gram65_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a032708650532053a771a580536572a372a172a072607272a0327053a771a5a372a07272a032705320a1b771a5a07272a0a1b76372a07272a07120a073807332707230 box30328_4_gram65_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a03270 box30328_4_gram65_run32_eq (box30328_4_gram65_run64_eq))

def box30328_4_gram65 : Tree 12 := .close 66 0x763063b8b3a56073865065205320321063b831b7b3a571a5607380536572a372607272a0637086505320a120321063b853a7b3a531a58053a372a172a072607272a032708650532053a771a580536572a372a172a072607272a0327053a771a5a372a07272a032705320a1b771a5a07272a0a1b76372a07272a07120a073807332707230
private theorem box30328_4_gram65_checked : box30328_4_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram63_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram65_run (by decide +kernel)

def box30328_4_gram63 : Tree 12 := .split 4 0x72a03120a0b52150 0 7 (133852244287610) box30328_4_gram64 box30328_4_gram65
private theorem box30328_4_gram63_checked : box30328_4_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram63_run box30328_4_gram63_left_eq box30328_4_gram63_right_eq box30328_4_gram64_checked box30328_4_gram65_checked

def box30328_4_gram59 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (86612758542120) box30328_4_gram60 box30328_4_gram63
private theorem box30328_4_gram59_checked : box30328_4_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram59_run box30328_4_gram59_left_eq box30328_4_gram59_right_eq box30328_4_gram60_checked box30328_4_gram63_checked

def box30328_4_gram47 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram48 box30328_4_gram59
private theorem box30328_4_gram47_checked : box30328_4_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram47_run box30328_4_gram47_left_eq box30328_4_gram47_right_eq box30328_4_gram48_checked box30328_4_gram59_checked

def box30328_4_gram39 : Tree 12 := .split 1 0x8073 0 5 (62993015669375) box30328_4_gram40 box30328_4_gram47
private theorem box30328_4_gram39_checked : box30328_4_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram39_run box30328_4_gram39_left_eq box30328_4_gram39_right_eq box30328_4_gram40_checked box30328_4_gram47_checked

private def box30328_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram38_right.bind (run row30328Orientation.signs 15 0xa270723032a7a073a320a073a320a073a372327072a6a67272a6a6727230))).map Grid.toRows)
private def box30328_4_gram66_run0 : Option (Grid 12) := box30328_4_gram66_run0Rows.map Grid.ofRows
private theorem box30328_4_gram66_run0_eq : (box30328_4_gram38_right.bind (run row30328Orientation.signs 15 0xa270723032a7a073a320a073a320a073a372327072a6a67272a6a6727230)) = box30328_4_gram66_run0 := by decide +kernel

private theorem box30328_4_gram66_run : box30328_4_gram38_right.bind (run row30328Orientation.signs 15 0xa270723032a7a073a320a073a320a073a372327072a6a67272a6a6727230) = box30328_4_gram66_run0 :=
  box30328_4_gram66_run0_eq

def box30328_4_gram66 : Tree 12 := .close 15 0xa270723032a7a073a320a073a320a073a372327072a6a67272a6a6727230
private theorem box30328_4_gram66_checked : box30328_4_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram66_run (by decide +kernel)

def box30328_4_gram38 : Tree 12 := .split 1 0x72a5 0 7 (157471987160355) box30328_4_gram39 box30328_4_gram66
private theorem box30328_4_gram38_checked : box30328_4_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram38_run box30328_4_gram38_left_eq box30328_4_gram38_right_eq box30328_4_gram39_checked box30328_4_gram66_checked

private def box30328_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75))).map Grid.toRows)
private def box30328_4_gram67_run0 : Option (Grid 12) := box30328_4_gram67_run0Rows.map Grid.ofRows
private theorem box30328_4_gram67_run0_eq : (box30328_4_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75)) = box30328_4_gram67_run0 := by decide +kernel

private theorem box30328_4_gram67_run : box30328_4_gram37_right.bind (run row30328Orientation.signs 5 0x72a68073a6b787b5ba75) = box30328_4_gram67_run0 :=
  box30328_4_gram67_run0_eq

private def box30328_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram67_run0 0 0 0 7 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram67_left : Option (Grid 12) := box30328_4_gram67_leftRows.map Grid.ofRows
private theorem box30328_4_gram67_left_eq : splitChild? row30328Orientation.signs box30328_4_gram67_run0 0 0 0 7 (157471987160355) false = box30328_4_gram67_left := by decide +kernel

private def box30328_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram67_run0 0 0 0 7 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram67_right : Option (Grid 12) := box30328_4_gram67_rightRows.map Grid.ofRows
private theorem box30328_4_gram67_right_eq : splitChild? row30328Orientation.signs box30328_4_gram67_run0 0 0 0 7 (157471987160355) true = box30328_4_gram67_right := by decide +kernel

private def box30328_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram67_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750))).map Grid.toRows)
private def box30328_4_gram68_run0 : Option (Grid 12) := box30328_4_gram68_run0Rows.map Grid.ofRows
private theorem box30328_4_gram68_run0_eq : (box30328_4_gram67_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750)) = box30328_4_gram68_run0 := by decide +kernel

private theorem box30328_4_gram68_run : box30328_4_gram67_left.bind (run row30328Orientation.signs 9 0x85735320321053b7b3a77580318080738750) = box30328_4_gram68_run0 :=
  box30328_4_gram68_run0_eq

def box30328_4_gram68 : Tree 12 := .close 9 0x85735320321053b7b3a77580318080738750
private theorem box30328_4_gram68_checked : box30328_4_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram68_run (by decide +kernel)

private def box30328_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram67_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_4_gram69_run0 : Option (Grid 12) := box30328_4_gram69_run0Rows.map Grid.ofRows
private theorem box30328_4_gram69_run0_eq : (box30328_4_gram67_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230)) = box30328_4_gram69_run0 := by decide +kernel

private theorem box30328_4_gram69_run : box30328_4_gram67_right.bind (run row30328Orientation.signs 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230) = box30328_4_gram69_run0 :=
  box30328_4_gram69_run0_eq

def box30328_4_gram69 : Tree 12 := .close 22 0xa27332707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230
private theorem box30328_4_gram69_checked : box30328_4_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram67_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram69_run (by decide +kernel)

def box30328_4_gram67 : Tree 12 := .split 5 0x72a68073a6b787b5ba75 0 7 (157471987160355) box30328_4_gram68 box30328_4_gram69
private theorem box30328_4_gram67_checked : box30328_4_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram67_run box30328_4_gram67_left_eq box30328_4_gram67_right_eq box30328_4_gram68_checked box30328_4_gram69_checked

def box30328_4_gram37 : Tree 12 := .split 2 0xa0737230 5 7 (-113348450107744) box30328_4_gram38 box30328_4_gram67
theorem box30328_4_gram37_checked : box30328_4_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram37_run box30328_4_gram37_left_eq box30328_4_gram37_right_eq box30328_4_gram38_checked box30328_4_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

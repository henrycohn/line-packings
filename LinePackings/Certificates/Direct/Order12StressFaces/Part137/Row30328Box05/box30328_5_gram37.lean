module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
private def box30328_5_gram37_run0 : Option (Grid 12) := box30328_5_gram37_run0Rows.map Grid.ofRows
private theorem box30328_5_gram37_run0_eq : (box30328_5_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_5_gram37_run0 := by decide +kernel

private theorem box30328_5_gram37_run : box30328_5_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_5_gram37_run0 :=
  box30328_5_gram37_run0_eq

private def box30328_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram37_run0 0 0 5 7 (-113907143854859) false).map Grid.toRows)
private def box30328_5_gram37_left : Option (Grid 12) := box30328_5_gram37_leftRows.map Grid.ofRows
private theorem box30328_5_gram37_left_eq : splitChild? row30328Orientation.signs box30328_5_gram37_run0 0 0 5 7 (-113907143854859) false = box30328_5_gram37_left := by decide +kernel

private def box30328_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram37_run0 0 0 5 7 (-113907143854859) true).map Grid.toRows)
private def box30328_5_gram37_right : Option (Grid 12) := box30328_5_gram37_rightRows.map Grid.ofRows
private theorem box30328_5_gram37_right_eq : splitChild? row30328Orientation.signs box30328_5_gram37_run0 0 0 5 7 (-113907143854859) true = box30328_5_gram37_right := by decide +kernel

private def box30328_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram37_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box30328_5_gram38_run0 : Option (Grid 12) := box30328_5_gram38_run0Rows.map Grid.ofRows
private theorem box30328_5_gram38_run0_eq : (box30328_5_gram37_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_5_gram38_run0 := by decide +kernel

private theorem box30328_5_gram38_run : box30328_5_gram37_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_5_gram38_run0 :=
  box30328_5_gram38_run0_eq

private def box30328_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram38_run0 0 0 0 5 (63442039038289) false).map Grid.toRows)
private def box30328_5_gram38_left : Option (Grid 12) := box30328_5_gram38_leftRows.map Grid.ofRows
private theorem box30328_5_gram38_left_eq : splitChild? row30328Orientation.signs box30328_5_gram38_run0 0 0 0 5 (63442039038289) false = box30328_5_gram38_left := by decide +kernel

private def box30328_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram38_run0 0 0 0 5 (63442039038289) true).map Grid.toRows)
private def box30328_5_gram38_right : Option (Grid 12) := box30328_5_gram38_rightRows.map Grid.ofRows
private theorem box30328_5_gram38_right_eq : splitChild? row30328Orientation.signs box30328_5_gram38_run0 0 0 0 5 (63442039038289) true = box30328_5_gram38_right := by decide +kernel

private def box30328_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram38_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150))).map Grid.toRows)
private def box30328_5_gram39_run0 : Option (Grid 12) := box30328_5_gram39_run0Rows.map Grid.ofRows
private theorem box30328_5_gram39_run0_eq : (box30328_5_gram38_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150)) = box30328_5_gram39_run0 := by decide +kernel

private theorem box30328_5_gram39_run : box30328_5_gram38_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150) = box30328_5_gram39_run0 :=
  box30328_5_gram39_run0_eq

private def box30328_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram39_run0 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram39_left : Option (Grid 12) := box30328_5_gram39_leftRows.map Grid.ofRows
private theorem box30328_5_gram39_left_eq : splitChild? row30328Orientation.signs box30328_5_gram39_run0 0 0 0 7 (157744806918971) false = box30328_5_gram39_left := by decide +kernel

private def box30328_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram39_run0 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram39_right : Option (Grid 12) := box30328_5_gram39_rightRows.map Grid.ofRows
private theorem box30328_5_gram39_right_eq : splitChild? row30328Orientation.signs box30328_5_gram39_run0 0 0 0 7 (157744806918971) true = box30328_5_gram39_right := by decide +kernel

private def box30328_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram39_left.bind (run row30328Orientation.signs 3 0xa05250212150))).map Grid.toRows)
private def box30328_5_gram40_run0 : Option (Grid 12) := box30328_5_gram40_run0Rows.map Grid.ofRows
private theorem box30328_5_gram40_run0_eq : (box30328_5_gram39_left.bind (run row30328Orientation.signs 3 0xa05250212150)) = box30328_5_gram40_run0 := by decide +kernel

private theorem box30328_5_gram40_run : box30328_5_gram39_left.bind (run row30328Orientation.signs 3 0xa05250212150) = box30328_5_gram40_run0 :=
  box30328_5_gram40_run0_eq

private def box30328_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram40_run0 0 0 5 7 (-159401667357086) false).map Grid.toRows)
private def box30328_5_gram40_left : Option (Grid 12) := box30328_5_gram40_leftRows.map Grid.ofRows
private theorem box30328_5_gram40_left_eq : splitChild? row30328Orientation.signs box30328_5_gram40_run0 0 0 5 7 (-159401667357086) false = box30328_5_gram40_left := by decide +kernel

private def box30328_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram40_run0 0 0 5 7 (-159401667357086) true).map Grid.toRows)
private def box30328_5_gram40_right : Option (Grid 12) := box30328_5_gram40_rightRows.map Grid.ofRows
private theorem box30328_5_gram40_right_eq : splitChild? row30328Orientation.signs box30328_5_gram40_run0 0 0 5 7 (-159401667357086) true = box30328_5_gram40_right := by decide +kernel

private def box30328_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram40_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_5_gram41_run0 : Option (Grid 12) := box30328_5_gram41_run0Rows.map Grid.ofRows
private theorem box30328_5_gram41_run0_eq : (box30328_5_gram40_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_5_gram41_run0 := by decide +kernel

private theorem box30328_5_gram41_run : box30328_5_gram40_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_5_gram41_run0 :=
  box30328_5_gram41_run0_eq

private def box30328_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram41_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram41_left : Option (Grid 12) := box30328_5_gram41_leftRows.map Grid.ofRows
private theorem box30328_5_gram41_left_eq : splitChild? row30328Orientation.signs box30328_5_gram41_run0 0 0 0 7 (134169114948800) false = box30328_5_gram41_left := by decide +kernel

private def box30328_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram41_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram41_right : Option (Grid 12) := box30328_5_gram41_rightRows.map Grid.ofRows
private theorem box30328_5_gram41_right_eq : splitChild? row30328Orientation.signs box30328_5_gram41_run0 0 0 0 7 (134169114948800) true = box30328_5_gram41_right := by decide +kernel

private def box30328_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram41_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_5_gram42_run0 : Option (Grid 12) := box30328_5_gram42_run0Rows.map Grid.ofRows
private theorem box30328_5_gram42_run0_eq : (box30328_5_gram41_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250)) = box30328_5_gram42_run0 := by decide +kernel

private theorem box30328_5_gram42_run : box30328_5_gram41_left.bind (run row30328Orientation.signs 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250) = box30328_5_gram42_run0 :=
  box30328_5_gram42_run0_eq

def box30328_5_gram42 : Tree 12 := .close 17 0x315053203120321053b731b771a5a132b3a071203120b073b3a2a372a07232707250
private theorem box30328_5_gram42_checked : box30328_5_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram42_run (by decide +kernel)

private def box30328_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230))).map Grid.toRows)
private def box30328_5_gram43_run0 : Option (Grid 12) := box30328_5_gram43_run0Rows.map Grid.ofRows
private theorem box30328_5_gram43_run0_eq : (box30328_5_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230)) = box30328_5_gram43_run0 := by decide +kernel

private theorem box30328_5_gram43_run : box30328_5_gram41_right.bind (run row30328Orientation.signs 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230) = box30328_5_gram43_run0 :=
  box30328_5_gram43_run0_eq

def box30328_5_gram43 : Tree 12 := .close 16 0x5320321053b731b771a5a132b3a071203120b073b3a2a372a072327072507230
private theorem box30328_5_gram43_checked : box30328_5_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram43_run (by decide +kernel)

def box30328_5_gram41 : Tree 12 := .split 1 0xba75 0 7 (134169114948800) box30328_5_gram42 box30328_5_gram43
private theorem box30328_5_gram41_checked : box30328_5_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram41_run box30328_5_gram41_left_eq box30328_5_gram41_right_eq box30328_5_gram42_checked box30328_5_gram43_checked

private theorem box30328_5_gram44_run : box30328_5_gram40_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram40_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram40_right

private def box30328_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram40_right 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram44_left : Option (Grid 12) := box30328_5_gram44_leftRows.map Grid.ofRows
private theorem box30328_5_gram44_left_eq : splitChild? row30328Orientation.signs box30328_5_gram40_right 0 0 0 7 (134169114948800) false = box30328_5_gram44_left := by decide +kernel

private def box30328_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram40_right 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram44_right : Option (Grid 12) := box30328_5_gram44_rightRows.map Grid.ofRows
private theorem box30328_5_gram44_right_eq : splitChild? row30328Orientation.signs box30328_5_gram40_right 0 0 0 7 (134169114948800) true = box30328_5_gram44_right := by decide +kernel

private def box30328_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250))).map Grid.toRows)
private def box30328_5_gram45_run0 : Option (Grid 12) := box30328_5_gram45_run0Rows.map Grid.ofRows
private theorem box30328_5_gram45_run0_eq : (box30328_5_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250)) = box30328_5_gram45_run0 := by decide +kernel

private theorem box30328_5_gram45_run : box30328_5_gram44_left.bind (run row30328Orientation.signs 7 0x70535370532053a7a37232707250) = box30328_5_gram45_run0 :=
  box30328_5_gram45_run0_eq

def box30328_5_gram45 : Tree 12 := .close 7 0x70535370532053a7a37232707250
private theorem box30328_5_gram45_checked : box30328_5_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram45_run (by decide +kernel)

private def box30328_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230))).map Grid.toRows)
private def box30328_5_gram46_run0 : Option (Grid 12) := box30328_5_gram46_run0Rows.map Grid.ofRows
private theorem box30328_5_gram46_run0_eq : (box30328_5_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230)) = box30328_5_gram46_run0 := by decide +kernel

private theorem box30328_5_gram46_run : box30328_5_gram44_right.bind (run row30328Orientation.signs 8 0x7530532053a732a7a372327072507230) = box30328_5_gram46_run0 :=
  box30328_5_gram46_run0_eq

def box30328_5_gram46 : Tree 12 := .close 8 0x7530532053a732a7a372327072507230
private theorem box30328_5_gram46_checked : box30328_5_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram46_run (by decide +kernel)

def box30328_5_gram44 : Tree 12 := .split 0 0x0 0 7 (134169114948800) box30328_5_gram45 box30328_5_gram46
private theorem box30328_5_gram44_checked : box30328_5_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram44_run box30328_5_gram44_left_eq box30328_5_gram44_right_eq box30328_5_gram45_checked box30328_5_gram46_checked

def box30328_5_gram40 : Tree 12 := .split 3 0xa05250212150 5 7 (-159401667357086) box30328_5_gram41 box30328_5_gram44
private theorem box30328_5_gram40_checked : box30328_5_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram40_run box30328_5_gram40_left_eq box30328_5_gram40_right_eq box30328_5_gram41_checked box30328_5_gram44_checked

private def box30328_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram39_right.bind (run row30328Orientation.signs 15 0xa2733270723032a7a372a32072a6a073a672a372327072a6a67272507230))).map Grid.toRows)
private def box30328_5_gram47_run0 : Option (Grid 12) := box30328_5_gram47_run0Rows.map Grid.ofRows
private theorem box30328_5_gram47_run0_eq : (box30328_5_gram39_right.bind (run row30328Orientation.signs 15 0xa2733270723032a7a372a32072a6a073a672a372327072a6a67272507230)) = box30328_5_gram47_run0 := by decide +kernel

private theorem box30328_5_gram47_run : box30328_5_gram39_right.bind (run row30328Orientation.signs 15 0xa2733270723032a7a372a32072a6a073a672a372327072a6a67272507230) = box30328_5_gram47_run0 :=
  box30328_5_gram47_run0_eq

def box30328_5_gram47 : Tree 12 := .close 15 0xa2733270723032a7a372a32072a6a073a672a372327072a6a67272507230
private theorem box30328_5_gram47_checked : box30328_5_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram47_run (by decide +kernel)

def box30328_5_gram39 : Tree 12 := .split 5 0x50212150b05150212150 0 7 (157744806918971) box30328_5_gram40 box30328_5_gram47
private theorem box30328_5_gram39_checked : box30328_5_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram39_run box30328_5_gram39_left_eq box30328_5_gram39_right_eq box30328_5_gram40_checked box30328_5_gram47_checked

private theorem box30328_5_gram48_run : box30328_5_gram38_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram38_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram38_right

private def box30328_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram38_right 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram48_left : Option (Grid 12) := box30328_5_gram48_leftRows.map Grid.ofRows
private theorem box30328_5_gram48_left_eq : splitChild? row30328Orientation.signs box30328_5_gram38_right 0 0 0 7 (157744806918971) false = box30328_5_gram48_left := by decide +kernel

private def box30328_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram38_right 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram48_right : Option (Grid 12) := box30328_5_gram48_rightRows.map Grid.ofRows
private theorem box30328_5_gram48_right_eq : splitChild? row30328Orientation.signs box30328_5_gram38_right 0 0 0 7 (157744806918971) true = box30328_5_gram48_right := by decide +kernel

private def box30328_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram48_left.bind (run row30328Orientation.signs 2 0xb0838073))).map Grid.toRows)
private def box30328_5_gram49_run0 : Option (Grid 12) := box30328_5_gram49_run0Rows.map Grid.ofRows
private theorem box30328_5_gram49_run0_eq : (box30328_5_gram48_left.bind (run row30328Orientation.signs 2 0xb0838073)) = box30328_5_gram49_run0 := by decide +kernel

private theorem box30328_5_gram49_run : box30328_5_gram48_left.bind (run row30328Orientation.signs 2 0xb0838073) = box30328_5_gram49_run0 :=
  box30328_5_gram49_run0_eq

private def box30328_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram49_run0 0 0 5 7 (-159401667357086) false).map Grid.toRows)
private def box30328_5_gram49_left : Option (Grid 12) := box30328_5_gram49_leftRows.map Grid.ofRows
private theorem box30328_5_gram49_left_eq : splitChild? row30328Orientation.signs box30328_5_gram49_run0 0 0 5 7 (-159401667357086) false = box30328_5_gram49_left := by decide +kernel

private def box30328_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram49_run0 0 0 5 7 (-159401667357086) true).map Grid.toRows)
private def box30328_5_gram49_right : Option (Grid 12) := box30328_5_gram49_rightRows.map Grid.ofRows
private theorem box30328_5_gram49_right_eq : splitChild? row30328Orientation.signs box30328_5_gram49_run0 0 0 5 7 (-159401667357086) true = box30328_5_gram49_right := by decide +kernel

private def box30328_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram49_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_5_gram50_run0 : Option (Grid 12) := box30328_5_gram50_run0Rows.map Grid.ofRows
private theorem box30328_5_gram50_run0_eq : (box30328_5_gram49_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_5_gram50_run0 := by decide +kernel

private theorem box30328_5_gram50_run : box30328_5_gram49_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_5_gram50_run0 :=
  box30328_5_gram50_run0_eq

private def box30328_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram50_run0 0 0 0 5 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram50_left : Option (Grid 12) := box30328_5_gram50_leftRows.map Grid.ofRows
private theorem box30328_5_gram50_left_eq : splitChild? row30328Orientation.signs box30328_5_gram50_run0 0 0 0 5 (87017731008459) false = box30328_5_gram50_left := by decide +kernel

private def box30328_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram50_run0 0 0 0 5 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram50_right : Option (Grid 12) := box30328_5_gram50_rightRows.map Grid.ofRows
private theorem box30328_5_gram50_right_eq : splitChild? row30328Orientation.signs box30328_5_gram50_run0 0 0 0 5 (87017731008459) true = box30328_5_gram50_right := by decide +kernel

private def box30328_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram50_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_5_gram51_run0 : Option (Grid 12) := box30328_5_gram51_run0Rows.map Grid.ofRows
private theorem box30328_5_gram51_run0_eq : (box30328_5_gram50_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_5_gram51_run0 := by decide +kernel

private theorem box30328_5_gram51_run : box30328_5_gram50_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_5_gram51_run0 :=
  box30328_5_gram51_run0_eq

private def box30328_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram51_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram51_left : Option (Grid 12) := box30328_5_gram51_leftRows.map Grid.ofRows
private theorem box30328_5_gram51_left_eq : splitChild? row30328Orientation.signs box30328_5_gram51_run0 0 0 0 7 (134169114948800) false = box30328_5_gram51_left := by decide +kernel

private def box30328_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram51_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram51_right : Option (Grid 12) := box30328_5_gram51_rightRows.map Grid.ofRows
private theorem box30328_5_gram51_right_eq : splitChild? row30328Orientation.signs box30328_5_gram51_run0 0 0 0 7 (134169114948800) true = box30328_5_gram51_right := by decide +kernel

private theorem box30328_5_gram52_run : box30328_5_gram51_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram51_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram51_left

private def box30328_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram51_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram52_left : Option (Grid 12) := box30328_5_gram52_leftRows.map Grid.ofRows
private theorem box30328_5_gram52_left_eq : splitChild? row30328Orientation.signs box30328_5_gram51_left 0 0 5 7 (-182148929108199) false = box30328_5_gram52_left := by decide +kernel

private def box30328_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram51_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram52_right : Option (Grid 12) := box30328_5_gram52_rightRows.map Grid.ofRows
private theorem box30328_5_gram52_right_eq : splitChild? row30328Orientation.signs box30328_5_gram51_left 0 0 5 7 (-182148929108199) true = box30328_5_gram52_right := by decide +kernel

private def box30328_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram52_left.bind (run row30328Orientation.signs 32 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053a3726372b052605265b0a1b0b3a053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270))).map Grid.toRows)
private def box30328_5_gram53_run0 : Option (Grid 12) := box30328_5_gram53_run0Rows.map Grid.ofRows
private theorem box30328_5_gram53_run0_eq : (box30328_5_gram52_left.bind (run row30328Orientation.signs 32 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053a3726372b052605265b0a1b0b3a053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270)) = box30328_5_gram53_run0 := by decide +kernel

private def box30328_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram53_run0.bind (run row30328Orientation.signs 18 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053))).map Grid.toRows)
private def box30328_5_gram53_run32 : Option (Grid 12) := box30328_5_gram53_run32Rows.map Grid.ofRows
private theorem box30328_5_gram53_run32_eq : (box30328_5_gram53_run0.bind (run row30328Orientation.signs 18 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053)) = box30328_5_gram53_run32 := by decide +kernel

private theorem box30328_5_gram53_run : box30328_5_gram52_left.bind (run row30328Orientation.signs 50 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053a3726372b052605265b0a1b0b3a053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270) = box30328_5_gram53_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053a3726372b052605265b0a1b0b3a053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270 box30328_5_gram53_run0_eq (box30328_5_gram53_run32_eq)

def box30328_5_gram53 : Tree 12 := .close 50 0x80638653805363726072763265325320321063b860b853b780b672b531a5b07386538053a3726372b052605265b0a1b0b3a053203120b210321063b853b731b771a5b073b3a2a372a0726072b052327086507120312072b5a1b5b2a5ba75657260723270
private theorem box30328_5_gram53_checked : box30328_5_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram53_run (by decide +kernel)

private def box30328_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram52_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a3725320321053b7a1b731b772b5b3a2a37271203120b210321031b772b5b073b3a03120b21071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram54_run0 : Option (Grid 12) := box30328_5_gram54_run0Rows.map Grid.ofRows
private theorem box30328_5_gram54_run0_eq : (box30328_5_gram52_right.bind (run row30328Orientation.signs 32 0x5031315053203120321053b731b7b3a571a5a3725320321053b7a1b731b772b5b3a2a37271203120b210321031b772b5b073b3a03120b21071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75)) = box30328_5_gram54_run0 := by decide +kernel

private def box30328_5_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram54_run0.bind (run row30328Orientation.signs 9 0x5031315053203120321053b731b7b3a571a5))).map Grid.toRows)
private def box30328_5_gram54_run32 : Option (Grid 12) := box30328_5_gram54_run32Rows.map Grid.ofRows
private theorem box30328_5_gram54_run32_eq : (box30328_5_gram54_run0.bind (run row30328Orientation.signs 9 0x5031315053203120321053b731b7b3a571a5)) = box30328_5_gram54_run32 := by decide +kernel

private theorem box30328_5_gram54_run : box30328_5_gram52_right.bind (run row30328Orientation.signs 41 0x5031315053203120321053b731b7b3a571a5a3725320321053b7a1b731b772b5b3a2a37271203120b210321031b772b5b073b3a03120b21071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75) = box30328_5_gram54_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x5031315053203120321053b731b7b3a571a5a3725320321053b7a1b731b772b5b3a2a37271203120b210321031b772b5b073b3a03120b21071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75 box30328_5_gram54_run0_eq (box30328_5_gram54_run32_eq)

def box30328_5_gram54 : Tree 12 := .close 41 0x5031315053203120321053b731b7b3a571a5a3725320321053b7a1b731b772b5b3a2a37271203120b210321031b772b5b073b3a03120b21071a5b073b3a2a372a072b052a0513270712072b5a1b5b2a5ba75
private theorem box30328_5_gram54_checked : box30328_5_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram54_run (by decide +kernel)

def box30328_5_gram52 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram53 box30328_5_gram54
private theorem box30328_5_gram52_checked : box30328_5_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram51_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram52_run box30328_5_gram52_left_eq box30328_5_gram52_right_eq box30328_5_gram53_checked box30328_5_gram54_checked

private def box30328_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram51_right.bind (run row30328Orientation.signs 32 0x763063b860738653607265b0b3a063707260532063b853b772b5b07360736072b052b3a072a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_5_gram55_run0 : Option (Grid 12) := box30328_5_gram55_run0Rows.map Grid.ofRows
private theorem box30328_5_gram55_run0_eq : (box30328_5_gram51_right.bind (run row30328Orientation.signs 32 0x763063b860738653607265b0b3a063707260532063b853b772b5b07360736072b052b3a072a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_5_gram55_run0 := by decide +kernel

private def box30328_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram55_run0.bind (run row30328Orientation.signs 8 0x763063b860738653607265b0b3a06370))).map Grid.toRows)
private def box30328_5_gram55_run32 : Option (Grid 12) := box30328_5_gram55_run32Rows.map Grid.ofRows
private theorem box30328_5_gram55_run32_eq : (box30328_5_gram55_run0.bind (run row30328Orientation.signs 8 0x763063b860738653607265b0b3a06370)) = box30328_5_gram55_run32 := by decide +kernel

private theorem box30328_5_gram55_run : box30328_5_gram51_right.bind (run row30328Orientation.signs 40 0x763063b860738653607265b0b3a063707260532063b853b772b5b07360736072b052b3a072a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_5_gram55_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x763063b860738653607265b0b3a063707260532063b853b772b5b07360736072b052b3a072a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_5_gram55_run0_eq (box30328_5_gram55_run32_eq)

def box30328_5_gram55 : Tree 12 := .close 40 0x763063b860738653607265b0b3a063707260532063b853b772b5b07360736072b052b3a072a0b21063b8b073a372a072b052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_5_gram55_checked : box30328_5_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram55_run (by decide +kernel)

def box30328_5_gram51 : Tree 12 := .split 2 0xb0522150 0 7 (134169114948800) box30328_5_gram52 box30328_5_gram55
private theorem box30328_5_gram51_checked : box30328_5_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram51_run box30328_5_gram51_left_eq box30328_5_gram51_right_eq box30328_5_gram52_checked box30328_5_gram55_checked

private def box30328_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram50_right.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_5_gram56_run0 : Option (Grid 12) := box30328_5_gram56_run0Rows.map Grid.ofRows
private theorem box30328_5_gram56_run0_eq : (box30328_5_gram50_right.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_5_gram56_run0 := by decide +kernel

private theorem box30328_5_gram56_run : box30328_5_gram50_right.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_5_gram56_run0 :=
  box30328_5_gram56_run0_eq

private def box30328_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram56_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram56_left : Option (Grid 12) := box30328_5_gram56_leftRows.map Grid.ofRows
private theorem box30328_5_gram56_left_eq : splitChild? row30328Orientation.signs box30328_5_gram56_run0 0 0 0 7 (134169114948800) false = box30328_5_gram56_left := by decide +kernel

private def box30328_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram56_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram56_right : Option (Grid 12) := box30328_5_gram56_rightRows.map Grid.ofRows
private theorem box30328_5_gram56_right_eq : splitChild? row30328Orientation.signs box30328_5_gram56_run0 0 0 0 7 (134169114948800) true = box30328_5_gram56_right := by decide +kernel

private def box30328_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram56_left.bind (run row30328Orientation.signs 1 0x7120))).map Grid.toRows)
private def box30328_5_gram57_run0 : Option (Grid 12) := box30328_5_gram57_run0Rows.map Grid.ofRows
private theorem box30328_5_gram57_run0_eq : (box30328_5_gram56_left.bind (run row30328Orientation.signs 1 0x7120)) = box30328_5_gram57_run0 := by decide +kernel

private theorem box30328_5_gram57_run : box30328_5_gram56_left.bind (run row30328Orientation.signs 1 0x7120) = box30328_5_gram57_run0 :=
  box30328_5_gram57_run0_eq

private def box30328_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram57_run0 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram57_left : Option (Grid 12) := box30328_5_gram57_leftRows.map Grid.ofRows
private theorem box30328_5_gram57_left_eq : splitChild? row30328Orientation.signs box30328_5_gram57_run0 0 0 5 7 (-182148929108199) false = box30328_5_gram57_left := by decide +kernel

private def box30328_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram57_run0 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram57_right : Option (Grid 12) := box30328_5_gram57_rightRows.map Grid.ofRows
private theorem box30328_5_gram57_right_eq : splitChild? row30328Orientation.signs box30328_5_gram57_run0 0 0 5 7 (-182148929108199) true = box30328_5_gram57_right := by decide +kernel

private def box30328_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram57_left.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75))).map Grid.toRows)
private def box30328_5_gram58_run0 : Option (Grid 12) := box30328_5_gram58_run0Rows.map Grid.ofRows
private theorem box30328_5_gram58_run0_eq : (box30328_5_gram57_left.bind (run row30328Orientation.signs 32 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75)) = box30328_5_gram58_run0 := by decide +kernel

private def box30328_5_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram58_run0.bind (run row30328Orientation.signs 6 0x76327230321063b8327672b5))).map Grid.toRows)
private def box30328_5_gram58_run32 : Option (Grid 12) := box30328_5_gram58_run32Rows.map Grid.ofRows
private theorem box30328_5_gram58_run32_eq : (box30328_5_gram58_run0.bind (run row30328Orientation.signs 6 0x76327230321063b8327672b5)) = box30328_5_gram58_run32 := by decide +kernel

private theorem box30328_5_gram58_run : box30328_5_gram57_left.bind (run row30328Orientation.signs 38 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75) = box30328_5_gram58_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75 box30328_5_gram58_run0_eq (box30328_5_gram58_run32_eq)

def box30328_5_gram58 : Tree 12 := .close 38 0x76327230321063b8327672b531a5638565838653a372637265b05320b210321063b853b731b772b571a5b073b052a1b0b3a08650b210b073b3a26572a372a0726072b0523270b2a572a5ba75
private theorem box30328_5_gram58_checked : box30328_5_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram58_run (by decide +kernel)

private def box30328_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram57_right.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310b21053b731b772b571a5b073a0726072b052a1b0b3a0b21072b5b0736572a372a072b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram59_run0 : Option (Grid 12) := box30328_5_gram59_run0Rows.map Grid.ofRows
private theorem box30328_5_gram59_run0_eq : (box30328_5_gram57_right.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310b21053b731b772b571a5b073a0726072b052a1b0b3a0b21072b5b0736572a372a072b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_5_gram59_run0 := by decide +kernel

private def box30328_5_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram59_run0.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310))).map Grid.toRows)
private def box30328_5_gram59_run32 : Option (Grid 12) := box30328_5_gram59_run32Rows.map Grid.ofRows
private theorem box30328_5_gram59_run32_eq : (box30328_5_gram59_run0.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310)) = box30328_5_gram59_run32 := by decide +kernel

private def box30328_5_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram59_run32.bind (run row30328Orientation.signs 1 0x8560))).map Grid.toRows)
private def box30328_5_gram59_run64 : Option (Grid 12) := box30328_5_gram59_run64Rows.map Grid.ofRows
private theorem box30328_5_gram59_run64_eq : (box30328_5_gram59_run32.bind (run row30328Orientation.signs 1 0x8560)) = box30328_5_gram59_run64 := by decide +kernel

private theorem box30328_5_gram59_run : box30328_5_gram57_right.bind (run row30328Orientation.signs 65 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310b21053b731b772b571a5b073a0726072b052a1b0b3a0b21072b5b0736572a372a072b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_5_gram59_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310b21053b731b772b571a5b073a0726072b052a1b0b3a0b21072b5b0736572a372a072b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_5_gram59_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310 box30328_5_gram59_run32_eq (box30328_5_gram59_run64_eq))

def box30328_5_gram59 : Tree 12 := .close 65 0x856086508520652060b882b680b66085b2656583b0738653805363726072b35265b0865082305320321063b853b731b772b571a5b07380536072a1b08650b3105310b21053b731b772b571a5b073a0726072b052a1b0b3a0b21072b5b0736572a372a072b052b3a072a0b210b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_5_gram59_checked : box30328_5_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram59_run (by decide +kernel)

def box30328_5_gram57 : Tree 12 := .split 1 0x7120 5 7 (-182148929108199) box30328_5_gram58 box30328_5_gram59
private theorem box30328_5_gram57_checked : box30328_5_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram56_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram57_run box30328_5_gram57_left_eq box30328_5_gram57_right_eq box30328_5_gram58_checked box30328_5_gram59_checked

private def box30328_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram56_right.bind (run row30328Orientation.signs 32 0x763063b886b0b3a08650652080b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230))).map Grid.toRows)
private def box30328_5_gram60_run0 : Option (Grid 12) := box30328_5_gram60_run0Rows.map Grid.ofRows
private theorem box30328_5_gram60_run0_eq : (box30328_5_gram56_right.bind (run row30328Orientation.signs 32 0x763063b886b0b3a08650652080b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230)) = box30328_5_gram60_run0 := by decide +kernel

private def box30328_5_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram60_run0.bind (run row30328Orientation.signs 4 0x763063b886b0b3a0))).map Grid.toRows)
private def box30328_5_gram60_run32 : Option (Grid 12) := box30328_5_gram60_run32Rows.map Grid.ofRows
private theorem box30328_5_gram60_run32_eq : (box30328_5_gram60_run0.bind (run row30328Orientation.signs 4 0x763063b886b0b3a0)) = box30328_5_gram60_run32 := by decide +kernel

private theorem box30328_5_gram60_run : box30328_5_gram56_right.bind (run row30328Orientation.signs 36 0x763063b886b0b3a08650652080b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230) = box30328_5_gram60_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b886b0b3a08650652080b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230 box30328_5_gram60_run0_eq (box30328_5_gram60_run32_eq)

def box30328_5_gram60 : Tree 12 := .close 36 0x763063b886b0b3a08650652080b6b0736073b0526052b3a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b073a0738073b3a26572a3726372a072607232707230
private theorem box30328_5_gram60_checked : box30328_5_gram60.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram60_run (by decide +kernel)

def box30328_5_gram56 : Tree 12 := .split 3 0x3120b0522150 0 7 (134169114948800) box30328_5_gram57 box30328_5_gram60
private theorem box30328_5_gram56_checked : box30328_5_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram56_run box30328_5_gram56_left_eq box30328_5_gram56_right_eq box30328_5_gram57_checked box30328_5_gram60_checked

def box30328_5_gram50 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (87017731008459) box30328_5_gram51 box30328_5_gram56
private theorem box30328_5_gram50_checked : box30328_5_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram50_run box30328_5_gram50_left_eq box30328_5_gram50_right_eq box30328_5_gram51_checked box30328_5_gram56_checked

private def box30328_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram49_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_5_gram61_run0 : Option (Grid 12) := box30328_5_gram61_run0Rows.map Grid.ofRows
private theorem box30328_5_gram61_run0_eq : (box30328_5_gram49_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_5_gram61_run0 := by decide +kernel

private theorem box30328_5_gram61_run : box30328_5_gram49_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_5_gram61_run0 :=
  box30328_5_gram61_run0_eq

private def box30328_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram61_run0 0 0 0 5 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram61_left : Option (Grid 12) := box30328_5_gram61_leftRows.map Grid.ofRows
private theorem box30328_5_gram61_left_eq : splitChild? row30328Orientation.signs box30328_5_gram61_run0 0 0 0 5 (87017731008459) false = box30328_5_gram61_left := by decide +kernel

private def box30328_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram61_run0 0 0 0 5 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram61_right : Option (Grid 12) := box30328_5_gram61_rightRows.map Grid.ofRows
private theorem box30328_5_gram61_right_eq : splitChild? row30328Orientation.signs box30328_5_gram61_run0 0 0 0 5 (87017731008459) true = box30328_5_gram61_right := by decide +kernel

private def box30328_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150))).map Grid.toRows)
private def box30328_5_gram62_run0 : Option (Grid 12) := box30328_5_gram62_run0Rows.map Grid.ofRows
private theorem box30328_5_gram62_run0_eq : (box30328_5_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150)) = box30328_5_gram62_run0 := by decide +kernel

private theorem box30328_5_gram62_run : box30328_5_gram61_left.bind (run row30328Orientation.signs 2 0xa0b52150) = box30328_5_gram62_run0 :=
  box30328_5_gram62_run0_eq

private def box30328_5_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram62_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram62_left : Option (Grid 12) := box30328_5_gram62_leftRows.map Grid.ofRows
private theorem box30328_5_gram62_left_eq : splitChild? row30328Orientation.signs box30328_5_gram62_run0 0 0 0 7 (134169114948800) false = box30328_5_gram62_left := by decide +kernel

private def box30328_5_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram62_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram62_right : Option (Grid 12) := box30328_5_gram62_rightRows.map Grid.ofRows
private theorem box30328_5_gram62_right_eq : splitChild? row30328Orientation.signs box30328_5_gram62_run0 0 0 0 7 (134169114948800) true = box30328_5_gram62_right := by decide +kernel

private def box30328_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram62_left.bind (run row30328Orientation.signs 32 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0))).map Grid.toRows)
private def box30328_5_gram63_run0 : Option (Grid 12) := box30328_5_gram63_run0Rows.map Grid.ofRows
private theorem box30328_5_gram63_run0_eq : (box30328_5_gram62_left.bind (run row30328Orientation.signs 32 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0)) = box30328_5_gram63_run0 := by decide +kernel

private def box30328_5_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram63_run0.bind (run row30328Orientation.signs 6 0x75305320321053b731b7b3a5))).map Grid.toRows)
private def box30328_5_gram63_run32 : Option (Grid 12) := box30328_5_gram63_run32Rows.map Grid.ofRows
private theorem box30328_5_gram63_run32_eq : (box30328_5_gram63_run0.bind (run row30328Orientation.signs 6 0x75305320321053b731b7b3a5)) = box30328_5_gram63_run32 := by decide +kernel

private theorem box30328_5_gram63_run : box30328_5_gram62_left.bind (run row30328Orientation.signs 38 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0) = box30328_5_gram63_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0 box30328_5_gram63_run0_eq (box30328_5_gram63_run32_eq)

def box30328_5_gram63 : Tree 12 := .close 38 0x75305320321053b731b7b3a571a5a372a1723270532071203120721053a771a5a37272a03270a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272a0a07272a0
private theorem box30328_5_gram63_checked : box30328_5_gram63.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram62_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram63_run (by decide +kernel)

private def box30328_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram62_right.bind (run row30328Orientation.signs 32 0x503153703150753053203120321053b731b7b3a571a5a37272a0325053203120a1b753a771a5a372a07272a032707120a1b7a07272a0a07272a07120a07372507230))).map Grid.toRows)
private def box30328_5_gram64_run0 : Option (Grid 12) := box30328_5_gram64_run0Rows.map Grid.ofRows
private theorem box30328_5_gram64_run0_eq : (box30328_5_gram62_right.bind (run row30328Orientation.signs 32 0x503153703150753053203120321053b731b7b3a571a5a37272a0325053203120a1b753a771a5a372a07272a032707120a1b7a07272a0a07272a07120a07372507230)) = box30328_5_gram64_run0 := by decide +kernel

private def box30328_5_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram64_run0.bind (run row30328Orientation.signs 1 0x5031))).map Grid.toRows)
private def box30328_5_gram64_run32 : Option (Grid 12) := box30328_5_gram64_run32Rows.map Grid.ofRows
private theorem box30328_5_gram64_run32_eq : (box30328_5_gram64_run0.bind (run row30328Orientation.signs 1 0x5031)) = box30328_5_gram64_run32 := by decide +kernel

private theorem box30328_5_gram64_run : box30328_5_gram62_right.bind (run row30328Orientation.signs 33 0x503153703150753053203120321053b731b7b3a571a5a37272a0325053203120a1b753a771a5a372a07272a032707120a1b7a07272a0a07272a07120a07372507230) = box30328_5_gram64_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x503153703150753053203120321053b731b7b3a571a5a37272a0325053203120a1b753a771a5a372a07272a032707120a1b7a07272a0a07272a07120a07372507230 box30328_5_gram64_run0_eq (box30328_5_gram64_run32_eq)

def box30328_5_gram64 : Tree 12 := .close 33 0x503153703150753053203120321053b731b7b3a571a5a37272a0325053203120a1b753a771a5a372a07272a032707120a1b7a07272a0a07272a07120a07372507230
private theorem box30328_5_gram64_checked : box30328_5_gram64.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram62_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram64_run (by decide +kernel)

def box30328_5_gram62 : Tree 12 := .split 2 0xa0b52150 0 7 (134169114948800) box30328_5_gram63 box30328_5_gram64
private theorem box30328_5_gram62_checked : box30328_5_gram62.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram61_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram62_run box30328_5_gram62_left_eq box30328_5_gram62_right_eq box30328_5_gram63_checked box30328_5_gram64_checked

private def box30328_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram61_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_5_gram65_run0 : Option (Grid 12) := box30328_5_gram65_run0Rows.map Grid.ofRows
private theorem box30328_5_gram65_run0_eq : (box30328_5_gram61_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_5_gram65_run0 := by decide +kernel

private theorem box30328_5_gram65_run : box30328_5_gram61_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_5_gram65_run0 :=
  box30328_5_gram65_run0_eq

private def box30328_5_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram65_run0 0 0 0 7 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram65_left : Option (Grid 12) := box30328_5_gram65_leftRows.map Grid.ofRows
private theorem box30328_5_gram65_left_eq : splitChild? row30328Orientation.signs box30328_5_gram65_run0 0 0 0 7 (134169114948800) false = box30328_5_gram65_left := by decide +kernel

private def box30328_5_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram65_run0 0 0 0 7 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram65_right : Option (Grid 12) := box30328_5_gram65_rightRows.map Grid.ofRows
private theorem box30328_5_gram65_right_eq : splitChild? row30328Orientation.signs box30328_5_gram65_run0 0 0 0 7 (134169114948800) true = box30328_5_gram65_right := by decide +kernel

private def box30328_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram65_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376a372a072a05172a063703270a120a0726072b27172a0a072721071a56372a05172a03270a1b771a5a072a05172a0a1b771a5a07272a07120a1b7a07272a07120))).map Grid.toRows)
private def box30328_5_gram66_run0 : Option (Grid 12) := box30328_5_gram66_run0Rows.map Grid.ofRows
private theorem box30328_5_gram66_run0_eq : (box30328_5_gram65_left.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376a372a072a05172a063703270a120a0726072b27172a0a072721071a56372a05172a03270a1b771a5a072a05172a0a1b771a5a07272a07120a1b7a07272a07120)) = box30328_5_gram66_run0 := by decide +kernel

private def box30328_5_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram66_run0.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376))).map Grid.toRows)
private def box30328_5_gram66_run32 : Option (Grid 12) := box30328_5_gram66_run32Rows.map Grid.ofRows
private theorem box30328_5_gram66_run32_eq : (box30328_5_gram66_run0.bind (run row30328Orientation.signs 32 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376)) = box30328_5_gram66_run32 := by decide +kernel

private def box30328_5_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram66_run32.bind (run row30328Orientation.signs 22 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b210))).map Grid.toRows)
private def box30328_5_gram66_run64 : Option (Grid 12) := box30328_5_gram66_run64Rows.map Grid.ofRows
private theorem box30328_5_gram66_run64_eq : (box30328_5_gram66_run32.bind (run row30328Orientation.signs 22 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b210)) = box30328_5_gram66_run64 := by decide +kernel

private theorem box30328_5_gram66_run : box30328_5_gram65_left.bind (run row30328Orientation.signs 86 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376a372a072a05172a063703270a120a0726072b27172a0a072721071a56372a05172a03270a1b771a5a072a05172a0a1b771a5a07272a07120a1b7a07272a07120) = box30328_5_gram66_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376a372a072a05172a063703270a120a0726072b27172a0a072721071a56372a05172a03270a1b771a5a072a05172a0a1b771a5a07272a07120a1b7a07272a07120 box30328_5_gram66_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376 box30328_5_gram66_run32_eq (box30328_5_gram66_run64_eq))

private def box30328_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram66_run64 0 0 5 7 (-137797475273108) false).map Grid.toRows)
private def box30328_5_gram66_left : Option (Grid 12) := box30328_5_gram66_leftRows.map Grid.ofRows
private theorem box30328_5_gram66_left_eq : splitChild? row30328Orientation.signs box30328_5_gram66_run64 0 0 5 7 (-137797475273108) false = box30328_5_gram66_left := by decide +kernel

private def box30328_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram66_run64 0 0 5 7 (-137797475273108) true).map Grid.toRows)
private def box30328_5_gram66_right : Option (Grid 12) := box30328_5_gram66_rightRows.map Grid.ofRows
private theorem box30328_5_gram66_right_eq : splitChild? row30328Orientation.signs box30328_5_gram66_run64 0 0 5 7 (-137797475273108) true = box30328_5_gram66_right := by decide +kernel

private def box30328_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram66_left.bind (run row30328Orientation.signs 4 0x7053537053203210))).map Grid.toRows)
private def box30328_5_gram67_run0 : Option (Grid 12) := box30328_5_gram67_run0Rows.map Grid.ofRows
private theorem box30328_5_gram67_run0_eq : (box30328_5_gram66_left.bind (run row30328Orientation.signs 4 0x7053537053203210)) = box30328_5_gram67_run0 := by decide +kernel

private theorem box30328_5_gram67_run : box30328_5_gram66_left.bind (run row30328Orientation.signs 4 0x7053537053203210) = box30328_5_gram67_run0 :=
  box30328_5_gram67_run0_eq

def box30328_5_gram67 : Tree 12 := .close 4 0x7053537053203210
private theorem box30328_5_gram67_checked : box30328_5_gram67.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram66_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram67_run (by decide +kernel)

private def box30328_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram66_right.bind (run row30328Orientation.signs 4 0x5370753053203210))).map Grid.toRows)
private def box30328_5_gram68_run0 : Option (Grid 12) := box30328_5_gram68_run0Rows.map Grid.ofRows
private theorem box30328_5_gram68_run0_eq : (box30328_5_gram66_right.bind (run row30328Orientation.signs 4 0x5370753053203210)) = box30328_5_gram68_run0 := by decide +kernel

private theorem box30328_5_gram68_run : box30328_5_gram66_right.bind (run row30328Orientation.signs 4 0x5370753053203210) = box30328_5_gram68_run0 :=
  box30328_5_gram68_run0_eq

def box30328_5_gram68 : Tree 12 := .close 4 0x5370753053203210
private theorem box30328_5_gram68_checked : box30328_5_gram68.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram66_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram68_run (by decide +kernel)

def box30328_5_gram66 : Tree 12 := .split 86 0x53b731b7b3a571a5ba75a37275b053207210321031b753a7b3a571a5b073a372b052b3a032a05320a120b2107210321071a531a5b073a372a072a051b3a032a05320a120721053a771a5a372a072b052a05172a032a0a120b210b073a372a072b052a05172a032a0a120b376a372a072a05172a063703270a120a0726072b27172a0a072721071a56372a05172a03270a1b771a5a072a05172a0a1b771a5a07272a07120a1b7a07272a07120 5 7 (-137797475273108) box30328_5_gram67 box30328_5_gram68
private theorem box30328_5_gram66_checked : box30328_5_gram66.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram65_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram66_run box30328_5_gram66_left_eq box30328_5_gram66_right_eq box30328_5_gram67_checked box30328_5_gram68_checked

private def box30328_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram65_right.bind (run row30328Orientation.signs 32 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a580536572a372a072607272a032708650532053a780536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_5_gram69_run0 : Option (Grid 12) := box30328_5_gram69_run0Rows.map Grid.ofRows
private theorem box30328_5_gram69_run0_eq : (box30328_5_gram65_right.bind (run row30328Orientation.signs 32 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a580536572a372a072607272a032708650532053a780536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a0a073807332707230)) = box30328_5_gram69_run0 := by decide +kernel

private def box30328_5_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram69_run0.bind (run row30328Orientation.signs 32 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a5))).map Grid.toRows)
private def box30328_5_gram69_run32 : Option (Grid 12) := box30328_5_gram69_run32Rows.map Grid.ofRows
private theorem box30328_5_gram69_run32_eq : (box30328_5_gram69_run0.bind (run row30328Orientation.signs 32 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a5)) = box30328_5_gram69_run32 := by decide +kernel

private theorem box30328_5_gram69_run : box30328_5_gram65_right.bind (run row30328Orientation.signs 64 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a580536572a372a072607272a032708650532053a780536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a0a073807332707230) = box30328_5_gram69_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a580536572a372a072607272a032708650532053a780536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a0a073807332707230 box30328_5_gram69_run0_eq (box30328_5_gram69_run32_eq)

def box30328_5_gram69 : Tree 12 := .close 64 0x7063637260727260762063b8b3a560738653a37272a0637065205320321063b853a7b3a531a56073a372a072607272a032a0637086505320a12063b853a7b3a580536572a372a072607272a032708650532053a780536572a372a072607272a03270532053a7a372a07272a03270a07272a06372a07272a0a073807332707230
private theorem box30328_5_gram69_checked : box30328_5_gram69.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram65_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram69_run (by decide +kernel)

def box30328_5_gram65 : Tree 12 := .split 2 0x31202150 0 7 (134169114948800) box30328_5_gram66 box30328_5_gram69
private theorem box30328_5_gram65_checked : box30328_5_gram65.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram61_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram65_run box30328_5_gram65_left_eq box30328_5_gram65_right_eq box30328_5_gram66_checked box30328_5_gram69_checked

def box30328_5_gram61 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (87017731008459) box30328_5_gram62 box30328_5_gram65
private theorem box30328_5_gram61_checked : box30328_5_gram61.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram61_run box30328_5_gram61_left_eq box30328_5_gram61_right_eq box30328_5_gram62_checked box30328_5_gram65_checked

def box30328_5_gram49 : Tree 12 := .split 2 0xb0838073 5 7 (-159401667357086) box30328_5_gram50 box30328_5_gram61
private theorem box30328_5_gram49_checked : box30328_5_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram48_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram49_run box30328_5_gram49_left_eq box30328_5_gram49_right_eq box30328_5_gram50_checked box30328_5_gram61_checked

private def box30328_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram48_right.bind (run row30328Orientation.signs 24 0xa07370a2a072a2707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_5_gram70_run0 : Option (Grid 12) := box30328_5_gram70_run0Rows.map Grid.ofRows
private theorem box30328_5_gram70_run0_eq : (box30328_5_gram48_right.bind (run row30328Orientation.signs 24 0xa07370a2a072a2707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230)) = box30328_5_gram70_run0 := by decide +kernel

private theorem box30328_5_gram70_run : box30328_5_gram48_right.bind (run row30328Orientation.signs 24 0xa07370a2a072a2707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230) = box30328_5_gram70_run0 :=
  box30328_5_gram70_run0_eq

def box30328_5_gram70 : Tree 12 := .close 24 0xa07370a2a072a2707230a32032a7a073a372a32072a6a073a672a3723270a32072a6a073a672a372327072a6a6727230
private theorem box30328_5_gram70_checked : box30328_5_gram70.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram70_run (by decide +kernel)

def box30328_5_gram48 : Tree 12 := .split 0 0x0 0 7 (157744806918971) box30328_5_gram49 box30328_5_gram70
private theorem box30328_5_gram48_checked : box30328_5_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram38_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram48_run box30328_5_gram48_left_eq box30328_5_gram48_right_eq box30328_5_gram49_checked box30328_5_gram70_checked

def box30328_5_gram38 : Tree 12 := .split 1 0x72a5 0 5 (63442039038289) box30328_5_gram39 box30328_5_gram48
private theorem box30328_5_gram38_checked : box30328_5_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram38_run box30328_5_gram38_left_eq box30328_5_gram38_right_eq box30328_5_gram39_checked box30328_5_gram48_checked

private def box30328_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram37_right.bind (run row30328Orientation.signs 10 0xb2a672a68073a6b765b7b3a775a687b5ba7565b7))).map Grid.toRows)
private def box30328_5_gram71_run0 : Option (Grid 12) := box30328_5_gram71_run0Rows.map Grid.ofRows
private theorem box30328_5_gram71_run0_eq : (box30328_5_gram37_right.bind (run row30328Orientation.signs 10 0xb2a672a68073a6b765b7b3a775a687b5ba7565b7)) = box30328_5_gram71_run0 := by decide +kernel

private theorem box30328_5_gram71_run : box30328_5_gram37_right.bind (run row30328Orientation.signs 10 0xb2a672a68073a6b765b7b3a775a687b5ba7565b7) = box30328_5_gram71_run0 :=
  box30328_5_gram71_run0_eq

private def box30328_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram71_run0 0 0 0 5 (63442039038289) false).map Grid.toRows)
private def box30328_5_gram71_left : Option (Grid 12) := box30328_5_gram71_leftRows.map Grid.ofRows
private theorem box30328_5_gram71_left_eq : splitChild? row30328Orientation.signs box30328_5_gram71_run0 0 0 0 5 (63442039038289) false = box30328_5_gram71_left := by decide +kernel

private def box30328_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram71_run0 0 0 0 5 (63442039038289) true).map Grid.toRows)
private def box30328_5_gram71_right : Option (Grid 12) := box30328_5_gram71_rightRows.map Grid.ofRows
private theorem box30328_5_gram71_right_eq : splitChild? row30328Orientation.signs box30328_5_gram71_run0 0 0 0 5 (63442039038289) true = box30328_5_gram71_right := by decide +kernel

private def box30328_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram71_left.bind (run row30328Orientation.signs 10 0x87535320321053b7318081508073502187502150))).map Grid.toRows)
private def box30328_5_gram72_run0 : Option (Grid 12) := box30328_5_gram72_run0Rows.map Grid.ofRows
private theorem box30328_5_gram72_run0_eq : (box30328_5_gram71_left.bind (run row30328Orientation.signs 10 0x87535320321053b7318081508073502187502150)) = box30328_5_gram72_run0 := by decide +kernel

private theorem box30328_5_gram72_run : box30328_5_gram71_left.bind (run row30328Orientation.signs 10 0x87535320321053b7318081508073502187502150) = box30328_5_gram72_run0 :=
  box30328_5_gram72_run0_eq

def box30328_5_gram72 : Tree 12 := .close 10 0x87535320321053b7318081508073502187502150
private theorem box30328_5_gram72_checked : box30328_5_gram72.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram71_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram72_run (by decide +kernel)

private def box30328_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram71_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150))).map Grid.toRows)
private def box30328_5_gram73_run0 : Option (Grid 12) := box30328_5_gram73_run0Rows.map Grid.ofRows
private theorem box30328_5_gram73_run0_eq : (box30328_5_gram71_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150)) = box30328_5_gram73_run0 := by decide +kernel

private theorem box30328_5_gram73_run : box30328_5_gram71_right.bind (run row30328Orientation.signs 5 0x31203210b05260522150) = box30328_5_gram73_run0 :=
  box30328_5_gram73_run0_eq

private def box30328_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram73_run0 0 0 0 7 (157744806918971) false).map Grid.toRows)
private def box30328_5_gram73_left : Option (Grid 12) := box30328_5_gram73_leftRows.map Grid.ofRows
private theorem box30328_5_gram73_left_eq : splitChild? row30328Orientation.signs box30328_5_gram73_run0 0 0 0 7 (157744806918971) false = box30328_5_gram73_left := by decide +kernel

private def box30328_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram73_run0 0 0 0 7 (157744806918971) true).map Grid.toRows)
private def box30328_5_gram73_right : Option (Grid 12) := box30328_5_gram73_rightRows.map Grid.ofRows
private theorem box30328_5_gram73_right_eq : splitChild? row30328Orientation.signs box30328_5_gram73_run0 0 0 0 7 (157744806918971) true = box30328_5_gram73_right := by decide +kernel

private def box30328_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram73_left.bind (run row30328Orientation.signs 24 0x7653658263728230652063205320321060b8b0a782b6a0858073b05253803180875086508150b210a8b7b08380738750))).map Grid.toRows)
private def box30328_5_gram74_run0 : Option (Grid 12) := box30328_5_gram74_run0Rows.map Grid.ofRows
private theorem box30328_5_gram74_run0_eq : (box30328_5_gram73_left.bind (run row30328Orientation.signs 24 0x7653658263728230652063205320321060b8b0a782b6a0858073b05253803180875086508150b210a8b7b08380738750)) = box30328_5_gram74_run0 := by decide +kernel

private theorem box30328_5_gram74_run : box30328_5_gram73_left.bind (run row30328Orientation.signs 24 0x7653658263728230652063205320321060b8b0a782b6a0858073b05253803180875086508150b210a8b7b08380738750) = box30328_5_gram74_run0 :=
  box30328_5_gram74_run0_eq

def box30328_5_gram74 : Tree 12 := .close 24 0x7653658263728230652063205320321060b8b0a782b6a0858073b05253803180875086508150b210a8b7b08380738750
private theorem box30328_5_gram74_checked : box30328_5_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram74_run (by decide +kernel)

private def box30328_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram73_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230))).map Grid.toRows)
private def box30328_5_gram75_run0 : Option (Grid 12) := box30328_5_gram75_run0Rows.map Grid.ofRows
private theorem box30328_5_gram75_run0_eq : (box30328_5_gram73_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230)) = box30328_5_gram75_run0 := by decide +kernel

private theorem box30328_5_gram75_run : box30328_5_gram73_right.bind (run row30328Orientation.signs 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230) = box30328_5_gram75_run0 :=
  box30328_5_gram75_run0_eq

def box30328_5_gram75 : Tree 12 := .close 14 0xa2733270723032a7a372a32072a6a073a672a372327072a6a6727230
private theorem box30328_5_gram75_checked : box30328_5_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram73_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram75_run (by decide +kernel)

def box30328_5_gram73 : Tree 12 := .split 5 0x31203210b05260522150 0 7 (157744806918971) box30328_5_gram74 box30328_5_gram75
private theorem box30328_5_gram73_checked : box30328_5_gram73.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram73_run box30328_5_gram73_left_eq box30328_5_gram73_right_eq box30328_5_gram74_checked box30328_5_gram75_checked

def box30328_5_gram71 : Tree 12 := .split 10 0xb2a672a68073a6b765b7b3a775a687b5ba7565b7 0 5 (63442039038289) box30328_5_gram72 box30328_5_gram73
private theorem box30328_5_gram71_checked : box30328_5_gram71.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram71_run box30328_5_gram71_left_eq box30328_5_gram71_right_eq box30328_5_gram72_checked box30328_5_gram73_checked

def box30328_5_gram37 : Tree 12 := .split 2 0xa0737230 5 7 (-113907143854859) box30328_5_gram38 box30328_5_gram71
theorem box30328_5_gram37_checked : box30328_5_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram37_run box30328_5_gram37_left_eq box30328_5_gram37_right_eq box30328_5_gram38_checked box30328_5_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

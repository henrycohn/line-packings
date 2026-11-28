module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram77_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75))).map Grid.toRows)
private def box30328_20_gram78_run0 : Option (Grid 12) := box30328_20_gram78_run0Rows.map Grid.ofRows
private theorem box30328_20_gram78_run0_eq : (box30328_20_gram77_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75)) = box30328_20_gram78_run0 := by decide +kernel

private theorem box30328_20_gram78_run : box30328_20_gram77_left.bind (run row30328Orientation.signs 4 0x3270b2a572a5ba75) = box30328_20_gram78_run0 :=
  box30328_20_gram78_run0_eq

private def box30328_20_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram78_run0 0 0 0 5 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram78_left : Option (Grid 12) := box30328_20_gram78_leftRows.map Grid.ofRows
private theorem box30328_20_gram78_left_eq : splitChild? row30328Orientation.signs box30328_20_gram78_run0 0 0 0 5 (93128684350646) false = box30328_20_gram78_left := by decide +kernel

private def box30328_20_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram78_run0 0 0 0 5 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram78_right : Option (Grid 12) := box30328_20_gram78_rightRows.map Grid.ofRows
private theorem box30328_20_gram78_right_eq : splitChild? row30328Orientation.signs box30328_20_gram78_run0 0 0 0 5 (93128684350646) true = box30328_20_gram78_right := by decide +kernel

private def box30328_20_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram78_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram79_run0 : Option (Grid 12) := box30328_20_gram79_run0Rows.map Grid.ofRows
private theorem box30328_20_gram79_run0_eq : (box30328_20_gram78_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram79_run0 := by decide +kernel

private theorem box30328_20_gram79_run : box30328_20_gram78_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram79_run0 :=
  box30328_20_gram79_run0_eq

private def box30328_20_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram79_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram79_left : Option (Grid 12) := box30328_20_gram79_leftRows.map Grid.ofRows
private theorem box30328_20_gram79_left_eq : splitChild? row30328Orientation.signs box30328_20_gram79_run0 0 0 0 7 (138943994674910) false = box30328_20_gram79_left := by decide +kernel

private def box30328_20_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram79_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram79_right : Option (Grid 12) := box30328_20_gram79_rightRows.map Grid.ofRows
private theorem box30328_20_gram79_right_eq : splitChild? row30328Orientation.signs box30328_20_gram79_run0 0 0 0 7 (138943994674910) true = box30328_20_gram79_right := by decide +kernel

private theorem box30328_20_gram80_run : box30328_20_gram79_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram79_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram79_left

private def box30328_20_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram79_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram80_left : Option (Grid 12) := box30328_20_gram80_leftRows.map Grid.ofRows
private theorem box30328_20_gram80_left_eq : splitChild? row30328Orientation.signs box30328_20_gram79_left 0 0 5 7 (-186531036850064) false = box30328_20_gram80_left := by decide +kernel

private def box30328_20_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram79_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram80_right : Option (Grid 12) := box30328_20_gram80_rightRows.map Grid.ofRows
private theorem box30328_20_gram80_right_eq : splitChild? row30328Orientation.signs box30328_20_gram79_left 0 0 5 7 (-186531036850064) true = box30328_20_gram80_right := by decide +kernel

private def box30328_20_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram80_left.bind (run row30328Orientation.signs 32 0x632032766073726363727632321063b831a58653a372637265b0a1b0b3a05320321063b872b531a5b052a1b0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b073b3a26572a372a0726072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram81_run0 : Option (Grid 12) := box30328_20_gram81_run0Rows.map Grid.ofRows
private theorem box30328_20_gram81_run0_eq : (box30328_20_gram80_left.bind (run row30328Orientation.signs 32 0x632032766073726363727632321063b831a58653a372637265b0a1b0b3a05320321063b872b531a5b052a1b0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b073b3a26572a372a0726072b052327072b5b2a5ba75)) = box30328_20_gram81_run0 := by decide +kernel

private def box30328_20_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram81_run0.bind (run row30328Orientation.signs 14 0x632032766073726363727632321063b831a58653a372637265b0a1b0))).map Grid.toRows)
private def box30328_20_gram81_run32 : Option (Grid 12) := box30328_20_gram81_run32Rows.map Grid.ofRows
private theorem box30328_20_gram81_run32_eq : (box30328_20_gram81_run0.bind (run row30328Orientation.signs 14 0x632032766073726363727632321063b831a58653a372637265b0a1b0)) = box30328_20_gram81_run32 := by decide +kernel

private theorem box30328_20_gram81_run : box30328_20_gram80_left.bind (run row30328Orientation.signs 46 0x632032766073726363727632321063b831a58653a372637265b0a1b0b3a05320321063b872b531a5b052a1b0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b073b3a26572a372a0726072b052327072b5b2a5ba75) = box30328_20_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x632032766073726363727632321063b831a58653a372637265b0a1b0b3a05320321063b872b531a5b052a1b0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b073b3a26572a372a0726072b052327072b5b2a5ba75 box30328_20_gram81_run0_eq (box30328_20_gram81_run32_eq)

def box30328_20_gram81 : Tree 12 := .close 46 0x632032766073726363727632321063b831a58653a372637265b0a1b0b3a05320321063b872b531a5b052a1b0865053203120b21053b7b0738053a372b3a032a0532053b7b3a7b073b3a26572a372a0726072b052327072b5b2a5ba75
private theorem box30328_20_gram81_checked : box30328_20_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram81_run (by decide +kernel)

private def box30328_20_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram80_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a7a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram82_run0 : Option (Grid 12) := box30328_20_gram82_run0Rows.map Grid.ofRows
private theorem box30328_20_gram82_run0_eq : (box30328_20_gram80_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a7a372a072b052327072b5b2a5ba75)) = box30328_20_gram82_run0 := by decide +kernel

private theorem box30328_20_gram82_run : box30328_20_gram80_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a7a372a072b052327072b5b2a5ba75) = box30328_20_gram82_run0 :=
  box30328_20_gram82_run0_eq

private def box30328_20_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram82_run0 0 0 0 5 (81674856769580) false).map Grid.toRows)
private def box30328_20_gram82_left : Option (Grid 12) := box30328_20_gram82_leftRows.map Grid.ofRows
private theorem box30328_20_gram82_left_eq : splitChild? row30328Orientation.signs box30328_20_gram82_run0 0 0 0 5 (81674856769580) false = box30328_20_gram82_left := by decide +kernel

private def box30328_20_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram82_run0 0 0 0 5 (81674856769580) true).map Grid.toRows)
private def box30328_20_gram82_right : Option (Grid 12) := box30328_20_gram82_rightRows.map Grid.ofRows
private theorem box30328_20_gram82_right_eq : splitChild? row30328Orientation.signs box30328_20_gram82_run0 0 0 0 5 (81674856769580) true = box30328_20_gram82_right := by decide +kernel

private theorem box30328_20_gram83_run : box30328_20_gram82_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram82_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram82_left

private def box30328_20_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram82_left 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram83_left : Option (Grid 12) := box30328_20_gram83_leftRows.map Grid.ofRows
private theorem box30328_20_gram83_left_eq : splitChild? row30328Orientation.signs box30328_20_gram82_left 0 0 0 7 (127490167093844) false = box30328_20_gram83_left := by decide +kernel

private def box30328_20_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram82_left 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram83_right : Option (Grid 12) := box30328_20_gram83_rightRows.map Grid.ofRows
private theorem box30328_20_gram83_right_eq : splitChild? row30328Orientation.signs box30328_20_gram82_left 0 0 0 7 (127490167093844) true = box30328_20_gram83_right := by decide +kernel

private def box30328_20_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram83_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250))).map Grid.toRows)
private def box30328_20_gram84_run0 : Option (Grid 12) := box30328_20_gram84_run0Rows.map Grid.ofRows
private theorem box30328_20_gram84_run0_eq : (box30328_20_gram83_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250)) = box30328_20_gram84_run0 := by decide +kernel

private theorem box30328_20_gram84_run : box30328_20_gram83_left.bind (run row30328Orientation.signs 7 0xb0a5b075b073b3a2a07232707250) = box30328_20_gram84_run0 :=
  box30328_20_gram84_run0_eq

def box30328_20_gram84 : Tree 12 := .close 7 0xb0a5b075b073b3a2a07232707250
private theorem box30328_20_gram84_checked : box30328_20_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram83_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram84_run (by decide +kernel)

private def box30328_20_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram83_right.bind (run row30328Orientation.signs 28 0x60b880b660b5b0a5b075b07386538053a072607265b0b3a072a08650532053b7b0a5b073a073b3a26572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_20_gram85_run0 : Option (Grid 12) := box30328_20_gram85_run0Rows.map Grid.ofRows
private theorem box30328_20_gram85_run0_eq : (box30328_20_gram83_right.bind (run row30328Orientation.signs 28 0x60b880b660b5b0a5b075b07386538053a072607265b0b3a072a08650532053b7b0a5b073a073b3a26572a3726372a0726072327072507230)) = box30328_20_gram85_run0 := by decide +kernel

private theorem box30328_20_gram85_run : box30328_20_gram83_right.bind (run row30328Orientation.signs 28 0x60b880b660b5b0a5b075b07386538053a072607265b0b3a072a08650532053b7b0a5b073a073b3a26572a3726372a0726072327072507230) = box30328_20_gram85_run0 :=
  box30328_20_gram85_run0_eq

def box30328_20_gram85 : Tree 12 := .close 28 0x60b880b660b5b0a5b075b07386538053a072607265b0b3a072a08650532053b7b0a5b073a073b3a26572a3726372a0726072327072507230
private theorem box30328_20_gram85_checked : box30328_20_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram83_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram85_run (by decide +kernel)

def box30328_20_gram83 : Tree 12 := .split 0 0x0 0 7 (127490167093844) box30328_20_gram84 box30328_20_gram85
private theorem box30328_20_gram83_checked : box30328_20_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram82_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram83_run box30328_20_gram83_left_eq box30328_20_gram83_right_eq box30328_20_gram84_checked box30328_20_gram85_checked

private def box30328_20_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram82_right.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b052b3a02150))).map Grid.toRows)
private def box30328_20_gram86_run0 : Option (Grid 12) := box30328_20_gram86_run0Rows.map Grid.ofRows
private theorem box30328_20_gram86_run0_eq : (box30328_20_gram82_right.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b052b3a02150)) = box30328_20_gram86_run0 := by decide +kernel

private def box30328_20_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram86_run0.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052))).map Grid.toRows)
private def box30328_20_gram86_run32 : Option (Grid 12) := box30328_20_gram86_run32Rows.map Grid.ofRows
private theorem box30328_20_gram86_run32_eq : (box30328_20_gram86_run0.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052)) = box30328_20_gram86_run32 := by decide +kernel

private def box30328_20_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram86_run32.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572))).map Grid.toRows)
private def box30328_20_gram86_run64 : Option (Grid 12) := box30328_20_gram86_run64Rows.map Grid.ofRows
private theorem box30328_20_gram86_run64_eq : (box30328_20_gram86_run32.bind (run row30328Orientation.signs 32 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572)) = box30328_20_gram86_run64 := by decide +kernel

private def box30328_20_gram86_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram86_run64.bind (run row30328Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30328_20_gram86_run96 : Option (Grid 12) := box30328_20_gram86_run96Rows.map Grid.ofRows
private theorem box30328_20_gram86_run96_eq : (box30328_20_gram86_run64.bind (run row30328Orientation.signs 1 0x63b8)) = box30328_20_gram86_run96 := by decide +kernel

private theorem box30328_20_gram86_run : box30328_20_gram82_right.bind (run row30328Orientation.signs 97 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b052b3a02150) = box30328_20_gram86_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b052b3a02150 box30328_20_gram86_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052 box30328_20_gram86_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572 box30328_20_gram86_run64_eq (box30328_20_gram86_run96_eq)))

private def box30328_20_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram86_run96 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram86_left : Option (Grid 12) := box30328_20_gram86_leftRows.map Grid.ofRows
private theorem box30328_20_gram86_left_eq : splitChild? row30328Orientation.signs box30328_20_gram86_run96 0 0 0 7 (127490167093844) false = box30328_20_gram86_left := by decide +kernel

private def box30328_20_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram86_run96 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram86_right : Option (Grid 12) := box30328_20_gram86_rightRows.map Grid.ofRows
private theorem box30328_20_gram86_right_eq : splitChild? row30328Orientation.signs box30328_20_gram86_run96 0 0 0 7 (127490167093844) true = box30328_20_gram86_right := by decide +kernel

private def box30328_20_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram86_left.bind (run row30328Orientation.signs 3 0x705353705310))).map Grid.toRows)
private def box30328_20_gram87_run0 : Option (Grid 12) := box30328_20_gram87_run0Rows.map Grid.ofRows
private theorem box30328_20_gram87_run0_eq : (box30328_20_gram86_left.bind (run row30328Orientation.signs 3 0x705353705310)) = box30328_20_gram87_run0 := by decide +kernel

private theorem box30328_20_gram87_run : box30328_20_gram86_left.bind (run row30328Orientation.signs 3 0x705353705310) = box30328_20_gram87_run0 :=
  box30328_20_gram87_run0_eq

def box30328_20_gram87 : Tree 12 := .close 3 0x705353705310
private theorem box30328_20_gram87_checked : box30328_20_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram87_run (by decide +kernel)

private def box30328_20_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram86_right.bind (run row30328Orientation.signs 3 0x763272303210))).map Grid.toRows)
private def box30328_20_gram88_run0 : Option (Grid 12) := box30328_20_gram88_run0Rows.map Grid.ofRows
private theorem box30328_20_gram88_run0_eq : (box30328_20_gram86_right.bind (run row30328Orientation.signs 3 0x763272303210)) = box30328_20_gram88_run0 := by decide +kernel

private theorem box30328_20_gram88_run : box30328_20_gram86_right.bind (run row30328Orientation.signs 3 0x763272303210) = box30328_20_gram88_run0 :=
  box30328_20_gram88_run0_eq

def box30328_20_gram88 : Tree 12 := .close 3 0x763272303210
private theorem box30328_20_gram88_checked : box30328_20_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram88_run (by decide +kernel)

def box30328_20_gram86 : Tree 12 := .split 97 0x63b853b731a58653a3726372b352a13265b0325053203120321063b853b772b531a5b073a3726072a132b3a08650b250325053203120b21053b772b5b07380536572a372a0726072b052b3a032505320b21053b772b5b073a372a072b052b3a032505320b21053b772b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a0b073b3a0b073b052b3a02150 0 7 (127490167093844) box30328_20_gram87 box30328_20_gram88
private theorem box30328_20_gram86_checked : box30328_20_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram86_run box30328_20_gram86_left_eq box30328_20_gram86_right_eq box30328_20_gram87_checked box30328_20_gram88_checked

def box30328_20_gram82 : Tree 12 := .split 11 0xb073b3a0b073b3a7a372a072b052327072b5b2a5ba75 0 5 (81674856769580) box30328_20_gram83 box30328_20_gram86
private theorem box30328_20_gram82_checked : box30328_20_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram82_run box30328_20_gram82_left_eq box30328_20_gram82_right_eq box30328_20_gram83_checked box30328_20_gram86_checked

def box30328_20_gram80 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram81 box30328_20_gram82
private theorem box30328_20_gram80_checked : box30328_20_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram80_run box30328_20_gram80_left_eq box30328_20_gram80_right_eq box30328_20_gram81_checked box30328_20_gram82_checked

private def box30328_20_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram79_right.bind (run row30328Orientation.signs 32 0x763063206073607263b872b58653637265b0b3a032706520b21072b56073b052b21063b853b7b073b3a08650b073b3a2ba72b05260525320b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_20_gram89_run0 : Option (Grid 12) := box30328_20_gram89_run0Rows.map Grid.ofRows
private theorem box30328_20_gram89_run0_eq : (box30328_20_gram79_right.bind (run row30328Orientation.signs 32 0x763063206073607263b872b58653637265b0b3a032706520b21072b56073b052b21063b853b7b073b3a08650b073b3a2ba72b05260525320b2a7a07380736572a3726372a07232707230)) = box30328_20_gram89_run0 := by decide +kernel

private def box30328_20_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram89_run0.bind (run row30328Orientation.signs 5 0x763063206073607263b8))).map Grid.toRows)
private def box30328_20_gram89_run32 : Option (Grid 12) := box30328_20_gram89_run32Rows.map Grid.ofRows
private theorem box30328_20_gram89_run32_eq : (box30328_20_gram89_run0.bind (run row30328Orientation.signs 5 0x763063206073607263b8)) = box30328_20_gram89_run32 := by decide +kernel

private theorem box30328_20_gram89_run : box30328_20_gram79_right.bind (run row30328Orientation.signs 37 0x763063206073607263b872b58653637265b0b3a032706520b21072b56073b052b21063b853b7b073b3a08650b073b3a2ba72b05260525320b2a7a07380736572a3726372a07232707230) = box30328_20_gram89_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x763063206073607263b872b58653637265b0b3a032706520b21072b56073b052b21063b853b7b073b3a08650b073b3a2ba72b05260525320b2a7a07380736572a3726372a07232707230 box30328_20_gram89_run0_eq (box30328_20_gram89_run32_eq)

def box30328_20_gram89 : Tree 12 := .close 37 0x763063206073607263b872b58653637265b0b3a032706520b21072b56073b052b21063b853b7b073b3a08650b073b3a2ba72b05260525320b2a7a07380736572a3726372a07232707230
private theorem box30328_20_gram89_checked : box30328_20_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram79_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram89_run (by decide +kernel)

def box30328_20_gram79 : Tree 12 := .split 1 0x2150 0 7 (138943994674910) box30328_20_gram80 box30328_20_gram89
private theorem box30328_20_gram79_checked : box30328_20_gram79.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram78_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram79_run box30328_20_gram79_left_eq box30328_20_gram79_right_eq box30328_20_gram80_checked box30328_20_gram89_checked

private def box30328_20_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram78_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_20_gram90_run0 : Option (Grid 12) := box30328_20_gram90_run0Rows.map Grid.ofRows
private theorem box30328_20_gram90_run0_eq : (box30328_20_gram78_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_20_gram90_run0 := by decide +kernel

private theorem box30328_20_gram90_run : box30328_20_gram78_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_20_gram90_run0 :=
  box30328_20_gram90_run0_eq

private def box30328_20_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram90_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram90_left : Option (Grid 12) := box30328_20_gram90_leftRows.map Grid.ofRows
private theorem box30328_20_gram90_left_eq : splitChild? row30328Orientation.signs box30328_20_gram90_run0 0 0 0 7 (138943994674910) false = box30328_20_gram90_left := by decide +kernel

private def box30328_20_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram90_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram90_right : Option (Grid 12) := box30328_20_gram90_rightRows.map Grid.ofRows
private theorem box30328_20_gram90_right_eq : splitChild? row30328Orientation.signs box30328_20_gram90_run0 0 0 0 7 (138943994674910) true = box30328_20_gram90_right := by decide +kernel

private theorem box30328_20_gram91_run : box30328_20_gram90_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram90_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram90_left

private def box30328_20_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram90_left 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram91_left : Option (Grid 12) := box30328_20_gram91_leftRows.map Grid.ofRows
private theorem box30328_20_gram91_left_eq : splitChild? row30328Orientation.signs box30328_20_gram90_left 0 0 5 7 (-186531036850064) false = box30328_20_gram91_left := by decide +kernel

private def box30328_20_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram90_left 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram91_right : Option (Grid 12) := box30328_20_gram91_rightRows.map Grid.ofRows
private theorem box30328_20_gram91_right_eq : splitChild? row30328Orientation.signs box30328_20_gram90_left 0 0 5 7 (-186531036850064) true = box30328_20_gram91_right := by decide +kernel

private def box30328_20_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram91_left.bind (run row30328Orientation.signs 32 0x63b831a5a3725372321031a5a3725372321031a5a3725372a1b053b772b5b073a072b052b3a032a08650b21072b5b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250))).map Grid.toRows)
private def box30328_20_gram92_run0 : Option (Grid 12) := box30328_20_gram92_run0Rows.map Grid.ofRows
private theorem box30328_20_gram92_run0_eq : (box30328_20_gram91_left.bind (run row30328Orientation.signs 32 0x63b831a5a3725372321031a5a3725372321031a5a3725372a1b053b772b5b073a072b052b3a032a08650b21072b5b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250)) = box30328_20_gram92_run0 := by decide +kernel

private def box30328_20_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram92_run0.bind (run row30328Orientation.signs 10 0x63b831a5a3725372321031a5a3725372321031a5))).map Grid.toRows)
private def box30328_20_gram92_run32 : Option (Grid 12) := box30328_20_gram92_run32Rows.map Grid.ofRows
private theorem box30328_20_gram92_run32_eq : (box30328_20_gram92_run0.bind (run row30328Orientation.signs 10 0x63b831a5a3725372321031a5a3725372321031a5)) = box30328_20_gram92_run32 := by decide +kernel

private theorem box30328_20_gram92_run : box30328_20_gram91_left.bind (run row30328Orientation.signs 42 0x63b831a5a3725372321031a5a3725372321031a5a3725372a1b053b772b5b073a072b052b3a032a08650b21072b5b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250) = box30328_20_gram92_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x63b831a5a3725372321031a5a3725372321031a5a3725372a1b053b772b5b073a072b052b3a032a08650b21072b5b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250 box30328_20_gram92_run0_eq (box30328_20_gram92_run32_eq)

private def box30328_20_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram92_run32 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram92_left : Option (Grid 12) := box30328_20_gram92_leftRows.map Grid.ofRows
private theorem box30328_20_gram92_left_eq : splitChild? row30328Orientation.signs box30328_20_gram92_run32 0 0 0 5 (104582511931712) false = box30328_20_gram92_left := by decide +kernel

private def box30328_20_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram92_run32 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram92_right : Option (Grid 12) := box30328_20_gram92_rightRows.map Grid.ofRows
private theorem box30328_20_gram92_right_eq : splitChild? row30328Orientation.signs box30328_20_gram92_run32 0 0 0 5 (104582511931712) true = box30328_20_gram92_right := by decide +kernel

private def box30328_20_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram92_left.bind (run row30328Orientation.signs 19 0x3276638565838563726386536372763265325320321063b88653637265b03150215053203210))).map Grid.toRows)
private def box30328_20_gram93_run0 : Option (Grid 12) := box30328_20_gram93_run0Rows.map Grid.ofRows
private theorem box30328_20_gram93_run0_eq : (box30328_20_gram92_left.bind (run row30328Orientation.signs 19 0x3276638565838563726386536372763265325320321063b88653637265b03150215053203210)) = box30328_20_gram93_run0 := by decide +kernel

private theorem box30328_20_gram93_run : box30328_20_gram92_left.bind (run row30328Orientation.signs 19 0x3276638565838563726386536372763265325320321063b88653637265b03150215053203210) = box30328_20_gram93_run0 :=
  box30328_20_gram93_run0_eq

def box30328_20_gram93 : Tree 12 := .close 19 0x3276638565838563726386536372763265325320321063b88653637265b03150215053203210
private theorem box30328_20_gram93_checked : box30328_20_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram93_run (by decide +kernel)

private def box30328_20_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram92_right.bind (run row30328Orientation.signs 12 0x763063b860738653637265b0321063b886536372605265b0))).map Grid.toRows)
private def box30328_20_gram94_run0 : Option (Grid 12) := box30328_20_gram94_run0Rows.map Grid.ofRows
private theorem box30328_20_gram94_run0_eq : (box30328_20_gram92_right.bind (run row30328Orientation.signs 12 0x763063b860738653637265b0321063b886536372605265b0)) = box30328_20_gram94_run0 := by decide +kernel

private theorem box30328_20_gram94_run : box30328_20_gram92_right.bind (run row30328Orientation.signs 12 0x763063b860738653637265b0321063b886536372605265b0) = box30328_20_gram94_run0 :=
  box30328_20_gram94_run0_eq

def box30328_20_gram94 : Tree 12 := .close 12 0x763063b860738653637265b0321063b886536372605265b0
private theorem box30328_20_gram94_checked : box30328_20_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram94_run (by decide +kernel)

def box30328_20_gram92 : Tree 12 := .split 42 0x63b831a5a3725372321031a5a3725372321031a5a3725372a1b053b772b5b073a072b052b3a032a08650b21072b5b073a372b0526052b3a032a0b210b0736572a372a072b052b3a772b5b2a5ba75a37232707250 0 5 (104582511931712) box30328_20_gram93 box30328_20_gram94
private theorem box30328_20_gram92_checked : box30328_20_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram92_run box30328_20_gram92_left_eq box30328_20_gram92_right_eq box30328_20_gram93_checked box30328_20_gram94_checked

private def box30328_20_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram91_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram95_run0 : Option (Grid 12) := box30328_20_gram95_run0Rows.map Grid.ofRows
private theorem box30328_20_gram95_run0_eq : (box30328_20_gram91_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75)) = box30328_20_gram95_run0 := by decide +kernel

private theorem box30328_20_gram95_run : box30328_20_gram91_right.bind (run row30328Orientation.signs 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75) = box30328_20_gram95_run0 :=
  box30328_20_gram95_run0_eq

private def box30328_20_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram95_run0 0 0 0 5 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram95_left : Option (Grid 12) := box30328_20_gram95_leftRows.map Grid.ofRows
private theorem box30328_20_gram95_left_eq : splitChild? row30328Orientation.signs box30328_20_gram95_run0 0 0 0 5 (104582511931712) false = box30328_20_gram95_left := by decide +kernel

private def box30328_20_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram95_run0 0 0 0 5 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram95_right : Option (Grid 12) := box30328_20_gram95_rightRows.map Grid.ofRows
private theorem box30328_20_gram95_right_eq : splitChild? row30328Orientation.signs box30328_20_gram95_run0 0 0 0 5 (104582511931712) true = box30328_20_gram95_right := by decide +kernel

private def box30328_20_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram95_left.bind (run row30328Orientation.signs 32 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a07120b210b073b3a0b0522150))).map Grid.toRows)
private def box30328_20_gram96_run0 : Option (Grid 12) := box30328_20_gram96_run0Rows.map Grid.ofRows
private theorem box30328_20_gram96_run0_eq : (box30328_20_gram95_left.bind (run row30328Orientation.signs 32 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a07120b210b073b3a0b0522150)) = box30328_20_gram96_run0 := by decide +kernel

private def box30328_20_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram96_run0.bind (run row30328Orientation.signs 32 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072))).map Grid.toRows)
private def box30328_20_gram96_run32 : Option (Grid 12) := box30328_20_gram96_run32Rows.map Grid.ofRows
private theorem box30328_20_gram96_run32_eq : (box30328_20_gram96_run0.bind (run row30328Orientation.signs 32 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072)) = box30328_20_gram96_run32 := by decide +kernel

private def box30328_20_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram96_run32.bind (run row30328Orientation.signs 15 0x7632321063b8865365726372b35265b0315053203120321063b853b772b5))).map Grid.toRows)
private def box30328_20_gram96_run64 : Option (Grid 12) := box30328_20_gram96_run64Rows.map Grid.ofRows
private theorem box30328_20_gram96_run64_eq : (box30328_20_gram96_run32.bind (run row30328Orientation.signs 15 0x7632321063b8865365726372b35265b0315053203120321063b853b772b5)) = box30328_20_gram96_run64 := by decide +kernel

private theorem box30328_20_gram96_run : box30328_20_gram95_left.bind (run row30328Orientation.signs 79 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a07120b210b073b3a0b0522150) = box30328_20_gram96_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a07120b210b073b3a0b0522150 box30328_20_gram96_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072 box30328_20_gram96_run32_eq (box30328_20_gram96_run64_eq))

def box30328_20_gram96 : Tree 12 := .close 79 0x7632321063b8865365726372b35265b0315053203120321063b853b772b531a5b073a3726072a132b3a08650b25053203120321053b731b772b571a5b0736572a372a172a0726072b3a0b2507120321031b772b571a5b073a372a172a072b052b3a032703120b21072b571a5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a03270b21072b5b073b052b3a07120b210b073b3a0b0522150
private theorem box30328_20_gram96_checked : box30328_20_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram95_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram96_run (by decide +kernel)

private def box30328_20_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram95_right.bind (run row30328Orientation.signs 32 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150))).map Grid.toRows)
private def box30328_20_gram97_run0 : Option (Grid 12) := box30328_20_gram97_run0Rows.map Grid.ofRows
private theorem box30328_20_gram97_run0_eq : (box30328_20_gram95_right.bind (run row30328Orientation.signs 32 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150)) = box30328_20_gram97_run0 := by decide +kernel

private def box30328_20_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram97_run0.bind (run row30328Orientation.signs 32 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072))).map Grid.toRows)
private def box30328_20_gram97_run32 : Option (Grid 12) := box30328_20_gram97_run32Rows.map Grid.ofRows
private theorem box30328_20_gram97_run32_eq : (box30328_20_gram97_run0.bind (run row30328Orientation.signs 32 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072)) = box30328_20_gram97_run32 := by decide +kernel

private def box30328_20_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram97_run32.bind (run row30328Orientation.signs 22 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072))).map Grid.toRows)
private def box30328_20_gram97_run64 : Option (Grid 12) := box30328_20_gram97_run64Rows.map Grid.ofRows
private theorem box30328_20_gram97_run64_eq : (box30328_20_gram97_run32.bind (run row30328Orientation.signs 22 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072)) = box30328_20_gram97_run64 := by decide +kernel

private theorem box30328_20_gram97_run : box30328_20_gram95_right.bind (run row30328Orientation.signs 86 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150) = box30328_20_gram97_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150 box30328_20_gram97_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072 box30328_20_gram97_run32_eq (box30328_20_gram97_run64_eq))

private def box30328_20_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram97_run64 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram97_left : Option (Grid 12) := box30328_20_gram97_leftRows.map Grid.ofRows
private theorem box30328_20_gram97_left_eq : splitChild? row30328Orientation.signs box30328_20_gram97_run64 0 0 0 7 (127490167093844) false = box30328_20_gram97_left := by decide +kernel

private def box30328_20_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram97_run64 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram97_right : Option (Grid 12) := box30328_20_gram97_rightRows.map Grid.ofRows
private theorem box30328_20_gram97_right_eq : splitChild? row30328Orientation.signs box30328_20_gram97_run64 0 0 0 7 (127490167093844) true = box30328_20_gram97_right := by decide +kernel

private def box30328_20_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram97_left.bind (run row30328Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30328_20_gram98_run0 : Option (Grid 12) := box30328_20_gram98_run0Rows.map Grid.ofRows
private theorem box30328_20_gram98_run0_eq : (box30328_20_gram97_left.bind (run row30328Orientation.signs 1 0x6532)) = box30328_20_gram98_run0 := by decide +kernel

private theorem box30328_20_gram98_run : box30328_20_gram97_left.bind (run row30328Orientation.signs 1 0x6532) = box30328_20_gram98_run0 :=
  box30328_20_gram98_run0_eq

def box30328_20_gram98 : Tree 12 := .close 1 0x6532
private theorem box30328_20_gram98_checked : box30328_20_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram98_run (by decide +kernel)

private def box30328_20_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram97_right.bind (run row30328Orientation.signs 1 0x6532))).map Grid.toRows)
private def box30328_20_gram99_run0 : Option (Grid 12) := box30328_20_gram99_run0Rows.map Grid.ofRows
private theorem box30328_20_gram99_run0_eq : (box30328_20_gram97_right.bind (run row30328Orientation.signs 1 0x6532)) = box30328_20_gram99_run0 := by decide +kernel

private theorem box30328_20_gram99_run : box30328_20_gram97_right.bind (run row30328Orientation.signs 1 0x6532) = box30328_20_gram99_run0 :=
  box30328_20_gram99_run0_eq

def box30328_20_gram99 : Tree 12 := .close 1 0x6532
private theorem box30328_20_gram99_checked : box30328_20_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram97_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram99_run (by decide +kernel)

def box30328_20_gram97 : Tree 12 := .split 86 0x63b865838653637286505320321063b872b58053b3528650b25031505320321053b731a5b0736572a3726072a132b3a05320321072b531a5a372a172b2505320321053b731b772b571a5b073b3a0b250b073a372a172a072b052b3a03270b21072b571a5b073a372a172a072b052b3a03270b21072b571a5b073b052b3a0b210b073a372a072b052b3a03270b21072b5b073b052b3a0b210b073b3a071203120a372a072b052327072502150 0 7 (127490167093844) box30328_20_gram98 box30328_20_gram99
private theorem box30328_20_gram97_checked : box30328_20_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram97_run box30328_20_gram97_left_eq box30328_20_gram97_right_eq box30328_20_gram98_checked box30328_20_gram99_checked

def box30328_20_gram95 : Tree 12 := .split 12 0xb073b3a0b073b3a7a372a072b052327072b5a1b5b2a5ba75 0 5 (104582511931712) box30328_20_gram96 box30328_20_gram97
private theorem box30328_20_gram95_checked : box30328_20_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram91_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram95_run box30328_20_gram95_left_eq box30328_20_gram95_right_eq box30328_20_gram96_checked box30328_20_gram97_checked

def box30328_20_gram91 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram92 box30328_20_gram95
private theorem box30328_20_gram91_checked : box30328_20_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram90_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram91_run box30328_20_gram91_left_eq box30328_20_gram91_right_eq box30328_20_gram92_checked box30328_20_gram95_checked

private def box30328_20_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram90_right.bind (run row30328Orientation.signs 32 0xa3203287827686758765a372a0727562726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_20_gram100_run0 : Option (Grid 12) := box30328_20_gram100_run0Rows.map Grid.ofRows
private theorem box30328_20_gram100_run0_eq : (box30328_20_gram90_right.bind (run row30328Orientation.signs 32 0xa3203287827686758765a372a0727562726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230)) = box30328_20_gram100_run0 := by decide +kernel

private def box30328_20_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram100_run0.bind (run row30328Orientation.signs 6 0xa3203287827686758765a372))).map Grid.toRows)
private def box30328_20_gram100_run32 : Option (Grid 12) := box30328_20_gram100_run32Rows.map Grid.ofRows
private theorem box30328_20_gram100_run32_eq : (box30328_20_gram100_run0.bind (run row30328Orientation.signs 6 0xa3203287827686758765a372)) = box30328_20_gram100_run32 := by decide +kernel

private theorem box30328_20_gram100_run : box30328_20_gram90_right.bind (run row30328Orientation.signs 38 0xa3203287827686758765a372a0727562726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230) = box30328_20_gram100_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa3203287827686758765a372a0727562726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230 box30328_20_gram100_run0_eq (box30328_20_gram100_run32_eq)

def box30328_20_gram100 : Tree 12 := .close 38 0xa3203287827686758765a372a0727562726087307620652082b680b66073b0528650b21063b880b6b073b3a08650b073b0526052b3a0b2a7b0a7b0a5a07380736572a3726372a07232707230
private theorem box30328_20_gram100_checked : box30328_20_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram100_run (by decide +kernel)

def box30328_20_gram90 : Tree 12 := .split 2 0x31202150 0 7 (138943994674910) box30328_20_gram91 box30328_20_gram100
private theorem box30328_20_gram90_checked : box30328_20_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram78_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram90_run box30328_20_gram90_left_eq box30328_20_gram90_right_eq box30328_20_gram91_checked box30328_20_gram100_checked

def box30328_20_gram78 : Tree 12 := .split 4 0x3270b2a572a5ba75 0 5 (93128684350646) box30328_20_gram79 box30328_20_gram90
theorem box30328_20_gram78_checked : box30328_20_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram77_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram78_run box30328_20_gram78_left_eq box30328_20_gram78_right_eq box30328_20_gram79_checked box30328_20_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

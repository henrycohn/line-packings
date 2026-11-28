module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram601_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram602_run0 : Option (Grid 12) := box30328_26_gram602_run0Rows.map Grid.ofRows
private theorem box30328_26_gram602_run0_eq : (box30328_26_gram601_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram602_run0 := by decide +kernel

private theorem box30328_26_gram602_run : box30328_26_gram601_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram602_run0 :=
  box30328_26_gram602_run0_eq

private def box30328_26_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram602_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram602_left : Option (Grid 12) := box30328_26_gram602_leftRows.map Grid.ofRows
private theorem box30328_26_gram602_left_eq : splitChild? row30328Orientation.signs box30328_26_gram602_run0 0 0 0 7 (140865401964689) false = box30328_26_gram602_left := by decide +kernel

private def box30328_26_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram602_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram602_right : Option (Grid 12) := box30328_26_gram602_rightRows.map Grid.ofRows
private theorem box30328_26_gram602_right_eq : splitChild? row30328Orientation.signs box30328_26_gram602_run0 0 0 0 7 (140865401964689) true = box30328_26_gram602_right := by decide +kernel

private def box30328_26_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram602_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_26_gram603_run0 : Option (Grid 12) := box30328_26_gram603_run0Rows.map Grid.ofRows
private theorem box30328_26_gram603_run0_eq : (box30328_26_gram602_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_26_gram603_run0 := by decide +kernel

private theorem box30328_26_gram603_run : box30328_26_gram602_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_26_gram603_run0 :=
  box30328_26_gram603_run0_eq

private def box30328_26_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram603_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram603_left : Option (Grid 12) := box30328_26_gram603_leftRows.map Grid.ofRows
private theorem box30328_26_gram603_left_eq : splitChild? row30328Orientation.signs box30328_26_gram603_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram603_left := by decide +kernel

private def box30328_26_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram603_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram603_right : Option (Grid 12) := box30328_26_gram603_rightRows.map Grid.ofRows
private theorem box30328_26_gram603_right_eq : splitChild? row30328Orientation.signs box30328_26_gram603_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram603_right := by decide +kernel

private def box30328_26_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram603_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram604_run0 : Option (Grid 12) := box30328_26_gram604_run0Rows.map Grid.ofRows
private theorem box30328_26_gram604_run0_eq : (box30328_26_gram603_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75)) = box30328_26_gram604_run0 := by decide +kernel

private theorem box30328_26_gram604_run : box30328_26_gram603_left.bind (run row30328Orientation.signs 4 0xa1b5b2a5b0a5ba75) = box30328_26_gram604_run0 :=
  box30328_26_gram604_run0_eq

private def box30328_26_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram604_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram604_left : Option (Grid 12) := box30328_26_gram604_leftRows.map Grid.ofRows
private theorem box30328_26_gram604_left_eq : splitChild? row30328Orientation.signs box30328_26_gram604_run0 0 0 0 5 (129547090978453) false = box30328_26_gram604_left := by decide +kernel

private def box30328_26_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram604_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram604_right : Option (Grid 12) := box30328_26_gram604_rightRows.map Grid.ofRows
private theorem box30328_26_gram604_right_eq : splitChild? row30328Orientation.signs box30328_26_gram604_run0 0 0 0 5 (129547090978453) true = box30328_26_gram604_right := by decide +kernel

private def box30328_26_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram604_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150))).map Grid.toRows)
private def box30328_26_gram605_run0 : Option (Grid 12) := box30328_26_gram605_run0Rows.map Grid.ofRows
private theorem box30328_26_gram605_run0_eq : (box30328_26_gram604_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150)) = box30328_26_gram605_run0 := by decide +kernel

private theorem box30328_26_gram605_run : box30328_26_gram604_left.bind (run row30328Orientation.signs 3 0xa0b5b0522150) = box30328_26_gram605_run0 :=
  box30328_26_gram605_run0_eq

private def box30328_26_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram605_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram605_left : Option (Grid 12) := box30328_26_gram605_leftRows.map Grid.ofRows
private theorem box30328_26_gram605_left_eq : splitChild? row30328Orientation.signs box30328_26_gram605_run0 0 0 0 7 (129547090978453) false = box30328_26_gram605_left := by decide +kernel

private def box30328_26_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram605_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram605_right : Option (Grid 12) := box30328_26_gram605_rightRows.map Grid.ofRows
private theorem box30328_26_gram605_right_eq : splitChild? row30328Orientation.signs box30328_26_gram605_run0 0 0 0 7 (129547090978453) true = box30328_26_gram605_right := by decide +kernel

private def box30328_26_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram605_left.bind (run row30328Orientation.signs 32 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b07331726072b052b3a0b2103210b0736572a3723172a072b052b271b3a072a032a0b1a571a5a175a372a172a072b052b27172a03270312071a5a172a07272a07120))).map Grid.toRows)
private def box30328_26_gram606_run0 : Option (Grid 12) := box30328_26_gram606_run0Rows.map Grid.ofRows
private theorem box30328_26_gram606_run0_eq : (box30328_26_gram605_left.bind (run row30328Orientation.signs 32 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b07331726072b052b3a0b2103210b0736572a3723172a072b052b271b3a072a032a0b1a571a5a175a372a172a072b052b27172a03270312071a5a172a07272a07120)) = box30328_26_gram606_run0 := by decide +kernel

private def box30328_26_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram606_run0.bind (run row30328Orientation.signs 25 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b073))).map Grid.toRows)
private def box30328_26_gram606_run32 : Option (Grid 12) := box30328_26_gram606_run32Rows.map Grid.ofRows
private theorem box30328_26_gram606_run32_eq : (box30328_26_gram606_run0.bind (run row30328Orientation.signs 25 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b073)) = box30328_26_gram606_run32 := by decide +kernel

private theorem box30328_26_gram606_run : box30328_26_gram605_left.bind (run row30328Orientation.signs 57 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b07331726072b052b3a0b2103210b0736572a3723172a072b052b271b3a072a032a0b1a571a5a175a372a172a072b052b27172a03270312071a5a172a07272a07120) = box30328_26_gram606_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b07331726072b052b3a0b2103210b0736572a3723172a072b052b271b3a072a032a0b1a571a5a175a372a172a072b052b27172a03270312071a5a172a07272a07120 box30328_26_gram606_run0_eq (box30328_26_gram606_run32_eq)

def box30328_26_gram606 : Tree 12 := .close 57 0x8562853282b6b265658386538253637265b0865082305320321053b7b07380738753607265b072a0b3703170531053b7b07331726072b052b3a0b2103210b0736572a3723172a072b052b271b3a072a032a0b1a571a5a175a372a172a072b052b27172a03270312071a5a172a07272a07120
private theorem box30328_26_gram606_checked : box30328_26_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram605_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram606_run (by decide +kernel)

private def box30328_26_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram605_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b7b07331726052b3a072a03270865071a56572a372a172a072b05272a071203120b210b2a7b0a5a0738073a0726072327072507230))).map Grid.toRows)
private def box30328_26_gram607_run0 : Option (Grid 12) := box30328_26_gram607_run0Rows.map Grid.ofRows
private theorem box30328_26_gram607_run0_eq : (box30328_26_gram605_right.bind (run row30328Orientation.signs 32 0x7632321063b88653637265b0865031505320321063b853b7b07331726052b3a072a03270865071a56572a372a172a072b05272a071203120b210b2a7b0a5a0738073a0726072327072507230)) = box30328_26_gram607_run0 := by decide +kernel

private def box30328_26_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram607_run0.bind (run row30328Orientation.signs 6 0x7632321063b88653637265b0))).map Grid.toRows)
private def box30328_26_gram607_run32 : Option (Grid 12) := box30328_26_gram607_run32Rows.map Grid.ofRows
private theorem box30328_26_gram607_run32_eq : (box30328_26_gram607_run0.bind (run row30328Orientation.signs 6 0x7632321063b88653637265b0)) = box30328_26_gram607_run32 := by decide +kernel

private theorem box30328_26_gram607_run : box30328_26_gram605_right.bind (run row30328Orientation.signs 38 0x7632321063b88653637265b0865031505320321063b853b7b07331726052b3a072a03270865071a56572a372a172a072b05272a071203120b210b2a7b0a5a0738073a0726072327072507230) = box30328_26_gram607_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x7632321063b88653637265b0865031505320321063b853b7b07331726052b3a072a03270865071a56572a372a172a072b05272a071203120b210b2a7b0a5a0738073a0726072327072507230 box30328_26_gram607_run0_eq (box30328_26_gram607_run32_eq)

def box30328_26_gram607 : Tree 12 := .close 38 0x7632321063b88653637265b0865031505320321063b853b7b07331726052b3a072a03270865071a56572a372a172a072b05272a071203120b210b2a7b0a5a0738073a0726072327072507230
private theorem box30328_26_gram607_checked : box30328_26_gram607.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram605_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram607_run (by decide +kernel)

def box30328_26_gram605 : Tree 12 := .split 3 0xa0b5b0522150 0 7 (129547090978453) box30328_26_gram606 box30328_26_gram607
private theorem box30328_26_gram605_checked : box30328_26_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram604_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram605_run box30328_26_gram605_left_eq box30328_26_gram605_right_eq box30328_26_gram606_checked box30328_26_gram607_checked

private def box30328_26_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram604_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150))).map Grid.toRows)
private def box30328_26_gram608_run0 : Option (Grid 12) := box30328_26_gram608_run0Rows.map Grid.ofRows
private theorem box30328_26_gram608_run0_eq : (box30328_26_gram604_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150)) = box30328_26_gram608_run0 := by decide +kernel

private theorem box30328_26_gram608_run : box30328_26_gram604_right.bind (run row30328Orientation.signs 4 0xa0b5b0a5b0522150) = box30328_26_gram608_run0 :=
  box30328_26_gram608_run0_eq

private def box30328_26_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram608_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram608_left : Option (Grid 12) := box30328_26_gram608_leftRows.map Grid.ofRows
private theorem box30328_26_gram608_left_eq : splitChild? row30328Orientation.signs box30328_26_gram608_run0 0 0 0 7 (129547090978453) false = box30328_26_gram608_left := by decide +kernel

private def box30328_26_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram608_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram608_right : Option (Grid 12) := box30328_26_gram608_rightRows.map Grid.ofRows
private theorem box30328_26_gram608_right_eq : splitChild? row30328Orientation.signs box30328_26_gram608_run0 0 0 0 7 (129547090978453) true = box30328_26_gram608_right := by decide +kernel

private def box30328_26_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram608_left.bind (run row30328Orientation.signs 32 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072b052b3a0b2a0b0736572a372b052b3a0b2a032a0b073a372a072b052b3a0b2a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120))).map Grid.toRows)
private def box30328_26_gram609_run0 : Option (Grid 12) := box30328_26_gram609_run0Rows.map Grid.ofRows
private theorem box30328_26_gram609_run0_eq : (box30328_26_gram608_left.bind (run row30328Orientation.signs 32 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072b052b3a0b2a0b0736572a372b052b3a0b2a032a0b073a372a072b052b3a0b2a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120)) = box30328_26_gram609_run0 := by decide +kernel

private def box30328_26_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram609_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072))).map Grid.toRows)
private def box30328_26_gram609_run32 : Option (Grid 12) := box30328_26_gram609_run32Rows.map Grid.ofRows
private theorem box30328_26_gram609_run32_eq : (box30328_26_gram609_run0.bind (run row30328Orientation.signs 32 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072)) = box30328_26_gram609_run32 := by decide +kernel

private def box30328_26_gram609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram609_run32.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_26_gram609_run64 : Option (Grid 12) := box30328_26_gram609_run64Rows.map Grid.ofRows
private theorem box30328_26_gram609_run64_eq : (box30328_26_gram609_run32.bind (run row30328Orientation.signs 1 0x7063)) = box30328_26_gram609_run64 := by decide +kernel

private theorem box30328_26_gram609_run : box30328_26_gram608_left.bind (run row30328Orientation.signs 65 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072b052b3a0b2a0b0736572a372b052b3a0b2a032a0b073a372a072b052b3a0b2a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120) = box30328_26_gram609_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072b052b3a0b2a0b0736572a372b052b3a0b2a032a0b073a372a072b052b3a0b2a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120 box30328_26_gram609_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072 box30328_26_gram609_run32_eq (box30328_26_gram609_run64_eq))

def box30328_26_gram609 : Tree 12 := .close 65 0x706360526370762063b865836073865363706520531063b860738653317263b8607286a0a853a8b072a063703210a8b780738753a672531053b7b073b37031726072b052b3a0b2a0b0736572a372b052b3a0b2a032a0b073a372a072b052b3a0b2a072a032a071a5a372a172a072b052b27172a03270312071a5a172a07272a07120
private theorem box30328_26_gram609_checked : box30328_26_gram609.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram608_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram609_run (by decide +kernel)

private def box30328_26_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram608_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b771a5b073a1723172b052605265a0b3a0b2a072a03270865071a56572a372a172a072b0526052b2a072a0a1207120b2a7b0a5a07380736572a072725072303120))).map Grid.toRows)
private def box30328_26_gram610_run0 : Option (Grid 12) := box30328_26_gram610_run0Rows.map Grid.ofRows
private theorem box30328_26_gram610_run0_eq : (box30328_26_gram608_right.bind (run row30328Orientation.signs 32 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b771a5b073a1723172b052605265a0b3a0b2a072a03270865071a56572a372a172a072b0526052b2a072a0a1207120b2a7b0a5a07380736572a072725072303120)) = box30328_26_gram610_run0 := by decide +kernel

private def box30328_26_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram610_run0.bind (run row30328Orientation.signs 22 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b7))).map Grid.toRows)
private def box30328_26_gram610_run32 : Option (Grid 12) := box30328_26_gram610_run32Rows.map Grid.ofRows
private theorem box30328_26_gram610_run32_eq : (box30328_26_gram610_run0.bind (run row30328Orientation.signs 22 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b7)) = box30328_26_gram610_run32 := by decide +kernel

private theorem box30328_26_gram610_run : box30328_26_gram608_right.bind (run row30328Orientation.signs 54 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b771a5b073a1723172b052605265a0b3a0b2a072a03270865071a56572a372a172a072b0526052b2a072a0a1207120b2a7b0a5a07380736572a072725072303120) = box30328_26_gram610_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b771a5b073a1723172b052605265a0b3a0b2a072a03270865071a56572a372a172a072b0526052b2a072a0a1207120b2a7b0a5a07380736572a072725072303120 box30328_26_gram610_run0_eq (box30328_26_gram610_run32_eq)

def box30328_26_gram610 : Tree 12 := .close 54 0x865353826372763285326532321063b882b665838653825365b0637031708650b25082305310321063b853b771a5b073a1723172b052605265a0b3a0b2a072a03270865071a56572a372a172a072b0526052b2a072a0a1207120b2a7b0a5a07380736572a072725072303120
private theorem box30328_26_gram610_checked : box30328_26_gram610.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram608_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram610_run (by decide +kernel)

def box30328_26_gram608 : Tree 12 := .split 4 0xa0b5b0a5b0522150 0 7 (129547090978453) box30328_26_gram609 box30328_26_gram610
private theorem box30328_26_gram608_checked : box30328_26_gram608.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram604_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram608_run box30328_26_gram608_left_eq box30328_26_gram608_right_eq box30328_26_gram609_checked box30328_26_gram610_checked

def box30328_26_gram604 : Tree 12 := .split 4 0xa1b5b2a5b0a5ba75 0 5 (129547090978453) box30328_26_gram605 box30328_26_gram608
private theorem box30328_26_gram604_checked : box30328_26_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram603_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram604_run box30328_26_gram604_left_eq box30328_26_gram604_right_eq box30328_26_gram605_checked box30328_26_gram608_checked

private def box30328_26_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram603_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75))).map Grid.toRows)
private def box30328_26_gram611_run0 : Option (Grid 12) := box30328_26_gram611_run0Rows.map Grid.ofRows
private theorem box30328_26_gram611_run0_eq : (box30328_26_gram603_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75)) = box30328_26_gram611_run0 := by decide +kernel

private theorem box30328_26_gram611_run : box30328_26_gram603_right.bind (run row30328Orientation.signs 3 0x65a787b5ba75) = box30328_26_gram611_run0 :=
  box30328_26_gram611_run0_eq

private def box30328_26_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram611_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram611_left : Option (Grid 12) := box30328_26_gram611_leftRows.map Grid.ofRows
private theorem box30328_26_gram611_left_eq : splitChild? row30328Orientation.signs box30328_26_gram611_run0 0 0 0 5 (129547090978453) false = box30328_26_gram611_left := by decide +kernel

private def box30328_26_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram611_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram611_right : Option (Grid 12) := box30328_26_gram611_rightRows.map Grid.ofRows
private theorem box30328_26_gram611_right_eq : splitChild? row30328Orientation.signs box30328_26_gram611_run0 0 0 0 5 (129547090978453) true = box30328_26_gram611_right := by decide +kernel

private def box30328_26_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram611_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150))).map Grid.toRows)
private def box30328_26_gram612_run0 : Option (Grid 12) := box30328_26_gram612_run0Rows.map Grid.ofRows
private theorem box30328_26_gram612_run0_eq : (box30328_26_gram611_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150)) = box30328_26_gram612_run0 := by decide +kernel

private theorem box30328_26_gram612_run : box30328_26_gram611_left.bind (run row30328Orientation.signs 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150) = box30328_26_gram612_run0 :=
  box30328_26_gram612_run0_eq

private def box30328_26_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram612_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram612_left : Option (Grid 12) := box30328_26_gram612_leftRows.map Grid.ofRows
private theorem box30328_26_gram612_left_eq : splitChild? row30328Orientation.signs box30328_26_gram612_run0 0 0 0 7 (129547090978453) false = box30328_26_gram612_left := by decide +kernel

private def box30328_26_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram612_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram612_right : Option (Grid 12) := box30328_26_gram612_rightRows.map Grid.ofRows
private theorem box30328_26_gram612_right_eq : splitChild? row30328Orientation.signs box30328_26_gram612_run0 0 0 0 7 (129547090978453) true = box30328_26_gram612_right := by decide +kernel

private def box30328_26_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram612_left.bind (run row30328Orientation.signs 14 0xb7507510b0a750a771a5b0a570a5a175a075a0727251715071207210))).map Grid.toRows)
private def box30328_26_gram613_run0 : Option (Grid 12) := box30328_26_gram613_run0Rows.map Grid.ofRows
private theorem box30328_26_gram613_run0_eq : (box30328_26_gram612_left.bind (run row30328Orientation.signs 14 0xb7507510b0a750a771a5b0a570a5a175a075a0727251715071207210)) = box30328_26_gram613_run0 := by decide +kernel

private theorem box30328_26_gram613_run : box30328_26_gram612_left.bind (run row30328Orientation.signs 14 0xb7507510b0a750a771a5b0a570a5a175a075a0727251715071207210) = box30328_26_gram613_run0 :=
  box30328_26_gram613_run0_eq

def box30328_26_gram613 : Tree 12 := .close 14 0xb7507510b0a750a771a5b0a570a5a175a075a0727251715071207210
private theorem box30328_26_gram613_checked : box30328_26_gram613.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram612_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram613_run (by decide +kernel)

private def box30328_26_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram612_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5865380536572a37263726072b05272a05320b210321063b853b731b7a2b5b3a5b1a571a5a372a172a07272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230))).map Grid.toRows)
private def box30328_26_gram614_run0 : Option (Grid 12) := box30328_26_gram614_run0Rows.map Grid.ofRows
private theorem box30328_26_gram614_run0_eq : (box30328_26_gram612_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6b3a5865380536572a37263726072b05272a05320b210321063b853b731b7a2b5b3a5b1a571a5a372a172a07272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230)) = box30328_26_gram614_run0 := by decide +kernel

private def box30328_26_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram614_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b6b3a5865380536572a37263726072))).map Grid.toRows)
private def box30328_26_gram614_run32 : Option (Grid 12) := box30328_26_gram614_run32Rows.map Grid.ofRows
private theorem box30328_26_gram614_run32_eq : (box30328_26_gram614_run0.bind (run row30328Orientation.signs 11 0x763063b860b880b6b3a5865380536572a37263726072)) = box30328_26_gram614_run32 := by decide +kernel

private theorem box30328_26_gram614_run : box30328_26_gram612_right.bind (run row30328Orientation.signs 43 0x763063b860b880b6b3a5865380536572a37263726072b05272a05320b210321063b853b731b7a2b5b3a5b1a571a5a372a172a07272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230) = box30328_26_gram614_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x763063b860b880b6b3a5865380536572a37263726072b05272a05320b210321063b853b731b7a2b5b3a5b1a571a5a372a172a07272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230 box30328_26_gram614_run0_eq (box30328_26_gram614_run32_eq)

def box30328_26_gram614 : Tree 12 := .close 43 0x763063b860b880b6b3a5865380536572a37263726072b05272a05320b210321063b853b731b7a2b5b3a5b1a571a5a372a172a07272a086505320a1207120b21053a7b2a7b0a7a07380736572a372a072607232707230
private theorem box30328_26_gram614_checked : box30328_26_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram612_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram614_run (by decide +kernel)

def box30328_26_gram612 : Tree 12 := .split 9 0x72a0a0b571a5b052a1b7b3a7b2a671202150 0 7 (129547090978453) box30328_26_gram613 box30328_26_gram614
private theorem box30328_26_gram612_checked : box30328_26_gram612.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram611_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram612_run box30328_26_gram612_left_eq box30328_26_gram612_right_eq box30328_26_gram613_checked box30328_26_gram614_checked

private def box30328_26_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram611_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150))).map Grid.toRows)
private def box30328_26_gram615_run0 : Option (Grid 12) := box30328_26_gram615_run0Rows.map Grid.ofRows
private theorem box30328_26_gram615_run0_eq : (box30328_26_gram611_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150)) = box30328_26_gram615_run0 := by decide +kernel

private theorem box30328_26_gram615_run : box30328_26_gram611_right.bind (run row30328Orientation.signs 5 0x72a0a0b5b052b2a62150) = box30328_26_gram615_run0 :=
  box30328_26_gram615_run0_eq

private def box30328_26_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram615_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram615_left : Option (Grid 12) := box30328_26_gram615_leftRows.map Grid.ofRows
private theorem box30328_26_gram615_left_eq : splitChild? row30328Orientation.signs box30328_26_gram615_run0 0 0 0 7 (129547090978453) false = box30328_26_gram615_left := by decide +kernel

private def box30328_26_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram615_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram615_right : Option (Grid 12) := box30328_26_gram615_rightRows.map Grid.ofRows
private theorem box30328_26_gram615_right_eq : splitChild? row30328Orientation.signs box30328_26_gram615_run0 0 0 0 7 (129547090978453) true = box30328_26_gram615_right := by decide +kernel

private def box30328_26_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram615_left.bind (run row30328Orientation.signs 32 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170b310a2b5b275b0733172a072b052b3a072a032a0b210a2b5b1a571a5a175a372a172a072b05272a032a03120b210b3a7b0a771a5a372a172a07272a032707120))).map Grid.toRows)
private def box30328_26_gram616_run0 : Option (Grid 12) := box30328_26_gram616_run0Rows.map Grid.ofRows
private theorem box30328_26_gram616_run0_eq : (box30328_26_gram615_left.bind (run row30328Orientation.signs 32 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170b310a2b5b275b0733172a072b052b3a072a032a0b210a2b5b1a571a5a175a372a172a072b05272a032a03120b210b3a7b0a771a5a372a172a07272a032707120)) = box30328_26_gram616_run0 := by decide +kernel

private def box30328_26_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram616_run0.bind (run row30328Orientation.signs 21 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170))).map Grid.toRows)
private def box30328_26_gram616_run32 : Option (Grid 12) := box30328_26_gram616_run32Rows.map Grid.ofRows
private theorem box30328_26_gram616_run32_eq : (box30328_26_gram616_run0.bind (run row30328Orientation.signs 21 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170)) = box30328_26_gram616_run32 := by decide +kernel

private theorem box30328_26_gram616_run : box30328_26_gram615_left.bind (run row30328Orientation.signs 53 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170b310a2b5b275b0733172a072b052b3a072a032a0b210a2b5b1a571a5a175a372a172a072b05272a032a03120b210b3a7b0a771a5a372a172a07272a032707120) = box30328_26_gram616_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170b310a2b5b275b0733172a072b052b3a072a032a0b210a2b5b1a571a5a175a372a172a072b05272a032a03120b210b3a7b0a771a5a372a172a07272a032707120 box30328_26_gram616_run0_eq (box30328_26_gram616_run32_eq)

def box30328_26_gram616 : Tree 12 := .close 53 0x52b6b286b2656583865382536372653282305310b210321063b853b78675b0738073657272a0b3703170b310a2b5b275b0733172a072b052b3a072a032a0b210a2b5b1a571a5a175a372a172a072b05272a032a03120b210b3a7b0a771a5a372a172a07272a032707120
private theorem box30328_26_gram616_checked : box30328_26_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram615_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram616_run (by decide +kernel)

private def box30328_26_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram615_right.bind (run row30328Orientation.signs 32 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b680b6b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230))).map Grid.toRows)
private def box30328_26_gram617_run0 : Option (Grid 12) := box30328_26_gram617_run0Rows.map Grid.ofRows
private theorem box30328_26_gram617_run0_eq : (box30328_26_gram615_right.bind (run row30328Orientation.signs 32 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b680b6b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230)) = box30328_26_gram617_run0 := by decide +kernel

private def box30328_26_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram617_run0.bind (run row30328Orientation.signs 20 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b6))).map Grid.toRows)
private def box30328_26_gram617_run32 : Option (Grid 12) := box30328_26_gram617_run32Rows.map Grid.ofRows
private theorem box30328_26_gram617_run32_eq : (box30328_26_gram617_run0.bind (run row30328Orientation.signs 20 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b6)) = box30328_26_gram617_run32 := by decide +kernel

private theorem box30328_26_gram617_run : box30328_26_gram615_right.bind (run row30328Orientation.signs 52 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b680b6b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230) = box30328_26_gram617_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b680b6b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230 box30328_26_gram617_run0_eq (box30328_26_gram617_run32_eq)

def box30328_26_gram617 : Tree 12 := .close 52 0x72868276768586758765658387638653825363728732653272a0873082305310321063b853b782b680b6b0733172a0726072b052b271b3a072a032a08650b1a571a56572a372a172a0726072b05272a0a12071203120b210b3a7b2a7b0a7a0738073a07232707230
private theorem box30328_26_gram617_checked : box30328_26_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram615_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram617_run (by decide +kernel)

def box30328_26_gram615 : Tree 12 := .split 5 0x72a0a0b5b052b2a62150 0 7 (129547090978453) box30328_26_gram616 box30328_26_gram617
private theorem box30328_26_gram615_checked : box30328_26_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram611_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram615_run box30328_26_gram615_left_eq box30328_26_gram615_right_eq box30328_26_gram616_checked box30328_26_gram617_checked

def box30328_26_gram611 : Tree 12 := .split 3 0x65a787b5ba75 0 5 (129547090978453) box30328_26_gram612 box30328_26_gram615
private theorem box30328_26_gram611_checked : box30328_26_gram611.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram603_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram611_run box30328_26_gram611_left_eq box30328_26_gram611_right_eq box30328_26_gram612_checked box30328_26_gram615_checked

def box30328_26_gram603 : Tree 12 := .split 2 0x63723270 5 7 (-147645824329605) box30328_26_gram604 box30328_26_gram611
private theorem box30328_26_gram603_checked : box30328_26_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram602_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram603_run box30328_26_gram603_left_eq box30328_26_gram603_right_eq box30328_26_gram604_checked box30328_26_gram611_checked

private def box30328_26_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram602_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230))).map Grid.toRows)
private def box30328_26_gram618_run0 : Option (Grid 12) := box30328_26_gram618_run0Rows.map Grid.ofRows
private theorem box30328_26_gram618_run0_eq : (box30328_26_gram602_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230)) = box30328_26_gram618_run0 := by decide +kernel

private theorem box30328_26_gram618_run : box30328_26_gram602_right.bind (run row30328Orientation.signs 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230) = box30328_26_gram618_run0 :=
  box30328_26_gram618_run0_eq

private def box30328_26_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram618_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram618_left : Option (Grid 12) := box30328_26_gram618_leftRows.map Grid.ofRows
private theorem box30328_26_gram618_left_eq : splitChild? row30328Orientation.signs box30328_26_gram618_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram618_left := by decide +kernel

private def box30328_26_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram618_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram618_right : Option (Grid 12) := box30328_26_gram618_rightRows.map Grid.ofRows
private theorem box30328_26_gram618_right_eq : splitChild? row30328Orientation.signs box30328_26_gram618_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram618_right := by decide +kernel

private def box30328_26_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram618_left.bind (run row30328Orientation.signs 29 0x763063b860b8b38780b6807387b086a0a850873080b6a0b5a875b052b2a08650a830873080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572))).map Grid.toRows)
private def box30328_26_gram619_run0 : Option (Grid 12) := box30328_26_gram619_run0Rows.map Grid.ofRows
private theorem box30328_26_gram619_run0_eq : (box30328_26_gram618_left.bind (run row30328Orientation.signs 29 0x763063b860b8b38780b6807387b086a0a850873080b6a0b5a875b052b2a08650a830873080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572)) = box30328_26_gram619_run0 := by decide +kernel

private theorem box30328_26_gram619_run : box30328_26_gram618_left.bind (run row30328Orientation.signs 29 0x763063b860b8b38780b6807387b086a0a850873080b6a0b5a875b052b2a08650a830873080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572) = box30328_26_gram619_run0 :=
  box30328_26_gram619_run0_eq

def box30328_26_gram619 : Tree 12 := .close 29 0x763063b860b8b38780b6807387b086a0a850873080b6a0b5a875b052b2a08650a830873080b6a0b5b05260528650b210b2a7b0a7b0a5ba756572
private theorem box30328_26_gram619_checked : box30328_26_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram618_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram619_run (by decide +kernel)

private def box30328_26_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram618_right.bind (run row30328Orientation.signs 32 0xa320a3b7b387328782b6a2b572b586758765b2658730652060738052825063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram620_run0 : Option (Grid 12) := box30328_26_gram620_run0Rows.map Grid.ofRows
private theorem box30328_26_gram620_run0_eq : (box30328_26_gram618_right.bind (run row30328Orientation.signs 32 0xa320a3b7b387328782b6a2b572b586758765b2658730652060738052825063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75)) = box30328_26_gram620_run0 := by decide +kernel

private def box30328_26_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram620_run0.bind (run row30328Orientation.signs 1 0xa320))).map Grid.toRows)
private def box30328_26_gram620_run32 : Option (Grid 12) := box30328_26_gram620_run32Rows.map Grid.ofRows
private theorem box30328_26_gram620_run32_eq : (box30328_26_gram620_run0.bind (run row30328Orientation.signs 1 0xa320)) = box30328_26_gram620_run32 := by decide +kernel

private theorem box30328_26_gram620_run : box30328_26_gram618_right.bind (run row30328Orientation.signs 33 0xa320a3b7b387328782b6a2b572b586758765b2658730652060738052825063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75) = box30328_26_gram620_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xa320a3b7b387328782b6a2b572b586758765b2658730652060738052825063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75 box30328_26_gram620_run0_eq (box30328_26_gram620_run32_eq)

def box30328_26_gram620 : Tree 12 := .close 33 0xa320a3b7b387328782b6a2b572b586758765b2658730652060738052825063b882b68052b3a08650823082b6a0b58073b052865065a7b3a7b2a7b2a687b5b0a5ba75
private theorem box30328_26_gram620_checked : box30328_26_gram620.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram618_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram620_run (by decide +kernel)

def box30328_26_gram618 : Tree 12 := .split 13 0xa3726052327060a2a6726572637272a6a0738073a67232707230 5 7 (-147645824329605) box30328_26_gram619 box30328_26_gram620
private theorem box30328_26_gram618_checked : box30328_26_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram602_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram618_run box30328_26_gram618_left_eq box30328_26_gram618_right_eq box30328_26_gram619_checked box30328_26_gram620_checked

def box30328_26_gram602 : Tree 12 := .split 1 0x2150 0 7 (140865401964689) box30328_26_gram603 box30328_26_gram618
theorem box30328_26_gram602_checked : box30328_26_gram602.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram601_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram602_run box30328_26_gram602_left_eq box30328_26_gram602_right_eq box30328_26_gram603_checked box30328_26_gram618_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

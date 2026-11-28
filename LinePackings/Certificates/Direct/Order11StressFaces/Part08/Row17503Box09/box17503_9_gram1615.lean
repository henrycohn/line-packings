module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1585_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram1615_run0 : Option (Grid 11) := box17503_9_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1615_run0_eq : (box17503_9_gram1585_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram1615_run0 := by decide +kernel

private theorem box17503_9_gram1615_run : box17503_9_gram1585_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram1615_run0 :=
  box17503_9_gram1615_run0_eq

private def box17503_9_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1615_run0 0 0 8 10 (-22478031068009) false).map Grid.toRows)
private def box17503_9_gram1615_left : Option (Grid 11) := box17503_9_gram1615_leftRows.map Grid.ofRows
private theorem box17503_9_gram1615_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1615_run0 0 0 8 10 (-22478031068009) false = box17503_9_gram1615_left := by decide +kernel

private def box17503_9_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1615_run0 0 0 8 10 (-22478031068009) true).map Grid.toRows)
private def box17503_9_gram1615_right : Option (Grid 11) := box17503_9_gram1615_rightRows.map Grid.ofRows
private theorem box17503_9_gram1615_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1615_run0 0 0 8 10 (-22478031068009) true = box17503_9_gram1615_right := by decide +kernel

private theorem box17503_9_gram1616_run : box17503_9_gram1615_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1615_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1615_left

private def box17503_9_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1615_left 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1616_left : Option (Grid 11) := box17503_9_gram1616_leftRows.map Grid.ofRows
private theorem box17503_9_gram1616_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1615_left 0 0 1 8 (125347651575098) false = box17503_9_gram1616_left := by decide +kernel

private def box17503_9_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1615_left 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1616_right : Option (Grid 11) := box17503_9_gram1616_rightRows.map Grid.ofRows
private theorem box17503_9_gram1616_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1615_left 0 0 1 8 (125347651575098) true = box17503_9_gram1616_right := by decide +kernel

private def box17503_9_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1616_left.bind (run row17503Orientation.signs 8 0x9031a285938182a0a28582a0a285918484a082a0a08140818031))).map Grid.toRows)
private def box17503_9_gram1617_run0 : Option (Grid 11) := box17503_9_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1617_run0_eq : (box17503_9_gram1616_left.bind (run row17503Orientation.signs 8 0x9031a285938182a0a28582a0a285918484a082a0a08140818031)) = box17503_9_gram1617_run0 := by decide +kernel

private def box17503_9_gram1617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1617_run0.bind (run row17503Orientation.signs 5 0x9031a285938182a0a285))).map Grid.toRows)
private def box17503_9_gram1617_run8 : Option (Grid 11) := box17503_9_gram1617_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1617_run8_eq : (box17503_9_gram1617_run0.bind (run row17503Orientation.signs 5 0x9031a285938182a0a285)) = box17503_9_gram1617_run8 := by decide +kernel

private theorem box17503_9_gram1617_run : box17503_9_gram1616_left.bind (run row17503Orientation.signs 13 0x9031a285938182a0a28582a0a285918484a082a0a08140818031) = box17503_9_gram1617_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9031a285938182a0a28582a0a285918484a082a0a08140818031 box17503_9_gram1617_run0_eq (box17503_9_gram1617_run8_eq)

private def box17503_9_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1617_run8 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1617_left : Option (Grid 11) := box17503_9_gram1617_leftRows.map Grid.ofRows
private theorem box17503_9_gram1617_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1617_run8 0 0 1 10 (185942216481569) false = box17503_9_gram1617_left := by decide +kernel

private def box17503_9_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1617_run8 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1617_right : Option (Grid 11) := box17503_9_gram1617_rightRows.map Grid.ofRows
private theorem box17503_9_gram1617_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1617_run8 0 0 1 10 (185942216481569) true = box17503_9_gram1617_right := by decide +kernel

private def box17503_9_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1617_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310431050a850a49184908484a140a1a081))).map Grid.toRows)
private def box17503_9_gram1618_run0 : Option (Grid 11) := box17503_9_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1618_run0_eq : (box17503_9_gram1617_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310431050a850a49184908484a140a1a081)) = box17503_9_gram1618_run0 := by decide +kernel

private def box17503_9_gram1618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1618_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310))).map Grid.toRows)
private def box17503_9_gram1618_run8 : Option (Grid 11) := box17503_9_gram1618_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1618_run8_eq : (box17503_9_gram1618_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310)) = box17503_9_gram1618_run8 := by decide +kernel

private def box17503_9_gram1618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1618_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a28592859184))).map Grid.toRows)
private def box17503_9_gram1618_run16 : Option (Grid 11) := box17503_9_gram1618_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1618_run16_eq : (box17503_9_gram1618_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a28592859184)) = box17503_9_gram1618_run16 := by decide +kernel

private def box17503_9_gram1618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1618_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381))).map Grid.toRows)
private def box17503_9_gram1618_run24 : Option (Grid 11) := box17503_9_gram1618_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1618_run24_eq : (box17503_9_gram1618_run16.bind (run row17503Orientation.signs 8 0xa092905292a19081a941918091a49052a932a9819381)) = box17503_9_gram1618_run24 := by decide +kernel

private def box17503_9_gram1618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1618_run24.bind (run row17503Orientation.signs 3 0xa092905292a1))).map Grid.toRows)
private def box17503_9_gram1618_run32 : Option (Grid 11) := box17503_9_gram1618_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1618_run32_eq : (box17503_9_gram1618_run24.bind (run row17503Orientation.signs 3 0xa092905292a1)) = box17503_9_gram1618_run32 := by decide +kernel

private theorem box17503_9_gram1618_run : box17503_9_gram1617_left.bind (run row17503Orientation.signs 35 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310431050a850a49184908484a140a1a081) = box17503_9_gram1618_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310431050a850a49184908484a140a1a081 box17503_9_gram1618_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310 box17503_9_gram1618_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a28592859184 box17503_9_gram1618_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa092905292a19081a941918091a49052a932a9819381 box17503_9_gram1618_run24_eq (box17503_9_gram1618_run32_eq))))

def box17503_9_gram1618 : Tree 11 := .close 35 0xa092905292a19081a941918091a49052a932a9819381923121a0958032404298a2859285918493814381908184a082a042a09580a310431050a850a49184908484a140a1a081
private theorem box17503_9_gram1618_checked : box17503_9_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1617_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1618_run (by decide +kernel)

private def box17503_9_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1617_right.bind (run row17503Orientation.signs 8 0x51a4938191844381908184a054a082a0a3104310908440a1a041))).map Grid.toRows)
private def box17503_9_gram1619_run0 : Option (Grid 11) := box17503_9_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1619_run0_eq : (box17503_9_gram1617_right.bind (run row17503Orientation.signs 8 0x51a4938191844381908184a054a082a0a3104310908440a1a041)) = box17503_9_gram1619_run0 := by decide +kernel

private def box17503_9_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1619_run0.bind (run row17503Orientation.signs 5 0x51a49381918443819081))).map Grid.toRows)
private def box17503_9_gram1619_run8 : Option (Grid 11) := box17503_9_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1619_run8_eq : (box17503_9_gram1619_run0.bind (run row17503Orientation.signs 5 0x51a49381918443819081)) = box17503_9_gram1619_run8 := by decide +kernel

private theorem box17503_9_gram1619_run : box17503_9_gram1617_right.bind (run row17503Orientation.signs 13 0x51a4938191844381908184a054a082a0a3104310908440a1a041) = box17503_9_gram1619_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x51a4938191844381908184a054a082a0a3104310908440a1a041 box17503_9_gram1619_run0_eq (box17503_9_gram1619_run8_eq)

private def box17503_9_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1619_run8 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1619_left : Option (Grid 11) := box17503_9_gram1619_leftRows.map Grid.ofRows
private theorem box17503_9_gram1619_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1619_run8 0 0 8 10 (-35052199176745) false = box17503_9_gram1619_left := by decide +kernel

private def box17503_9_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1619_run8 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1619_right : Option (Grid 11) := box17503_9_gram1619_rightRows.map Grid.ofRows
private theorem box17503_9_gram1619_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1619_run8 0 0 8 10 (-35052199176745) true = box17503_9_gram1619_right := by decide +kernel

private def box17503_9_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1619_left.bind (run row17503Orientation.signs 8 0xa1949180a92090529285954354a153a851a850a8a285))).map Grid.toRows)
private def box17503_9_gram1620_run0 : Option (Grid 11) := box17503_9_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1620_run0_eq : (box17503_9_gram1619_left.bind (run row17503Orientation.signs 8 0xa1949180a92090529285954354a153a851a850a8a285)) = box17503_9_gram1620_run0 := by decide +kernel

private def box17503_9_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1620_run0.bind (run row17503Orientation.signs 3 0xa1949180a920))).map Grid.toRows)
private def box17503_9_gram1620_run8 : Option (Grid 11) := box17503_9_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1620_run8_eq : (box17503_9_gram1620_run0.bind (run row17503Orientation.signs 3 0xa1949180a920)) = box17503_9_gram1620_run8 := by decide +kernel

private theorem box17503_9_gram1620_run : box17503_9_gram1619_left.bind (run row17503Orientation.signs 11 0xa1949180a92090529285954354a153a851a850a8a285) = box17503_9_gram1620_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa1949180a92090529285954354a153a851a850a8a285 box17503_9_gram1620_run0_eq (box17503_9_gram1620_run8_eq)

def box17503_9_gram1620 : Tree 11 := .close 11 0xa1949180a92090529285954354a153a851a850a8a285
private theorem box17503_9_gram1620_checked : box17503_9_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1619_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1620_run (by decide +kernel)

private def box17503_9_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1619_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438184a082a0a3109184a08184a0a980))).map Grid.toRows)
private def box17503_9_gram1621_run0 : Option (Grid 11) := box17503_9_gram1621_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1621_run0_eq : (box17503_9_gram1619_right.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438184a082a0a3109184a08184a0a980)) = box17503_9_gram1621_run0 := by decide +kernel

private def box17503_9_gram1621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1621_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a28592a3a9439381))).map Grid.toRows)
private def box17503_9_gram1621_run8 : Option (Grid 11) := box17503_9_gram1621_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1621_run8_eq : (box17503_9_gram1621_run0.bind (run row17503Orientation.signs 7 0x82a992a8a298a28592a3a9439381)) = box17503_9_gram1621_run8 := by decide +kernel

private theorem box17503_9_gram1621_run : box17503_9_gram1619_right.bind (run row17503Orientation.signs 15 0x82a992a8a298a28592a3a9439381438184a082a0a3109184a08184a0a980) = box17503_9_gram1621_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a992a8a298a28592a3a9439381438184a082a0a3109184a08184a0a980 box17503_9_gram1621_run0_eq (box17503_9_gram1621_run8_eq)

def box17503_9_gram1621 : Tree 11 := .close 15 0x82a992a8a298a28592a3a9439381438184a082a0a3109184a08184a0a980
private theorem box17503_9_gram1621_checked : box17503_9_gram1621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1619_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1621_run (by decide +kernel)

def box17503_9_gram1619 : Tree 11 := .split 13 0x51a4938191844381908184a054a082a0a3104310908440a1a041 8 10 (-35052199176745) box17503_9_gram1620 box17503_9_gram1621
private theorem box17503_9_gram1619_checked : box17503_9_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1617_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1619_run box17503_9_gram1619_left_eq box17503_9_gram1619_right_eq box17503_9_gram1620_checked box17503_9_gram1621_checked

def box17503_9_gram1617 : Tree 11 := .split 13 0x9031a285938182a0a28582a0a285918484a082a0a08140818031 1 10 (185942216481569) box17503_9_gram1618 box17503_9_gram1619
private theorem box17503_9_gram1617_checked : box17503_9_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1616_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1617_run box17503_9_gram1617_left_eq box17503_9_gram1617_right_eq box17503_9_gram1618_checked box17503_9_gram1619_checked

private def box17503_9_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1616_right.bind (run row17503Orientation.signs 3 0x84a0a0818031))).map Grid.toRows)
private def box17503_9_gram1622_run0 : Option (Grid 11) := box17503_9_gram1622_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1622_run0_eq : (box17503_9_gram1616_right.bind (run row17503Orientation.signs 3 0x84a0a0818031)) = box17503_9_gram1622_run0 := by decide +kernel

private theorem box17503_9_gram1622_run : box17503_9_gram1616_right.bind (run row17503Orientation.signs 3 0x84a0a0818031) = box17503_9_gram1622_run0 :=
  box17503_9_gram1622_run0_eq

private def box17503_9_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1622_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1622_left : Option (Grid 11) := box17503_9_gram1622_leftRows.map Grid.ofRows
private theorem box17503_9_gram1622_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1622_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1622_left := by decide +kernel

private def box17503_9_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1622_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1622_right : Option (Grid 11) := box17503_9_gram1622_rightRows.map Grid.ofRows
private theorem box17503_9_gram1622_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1622_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1622_right := by decide +kernel

private def box17503_9_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1622_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081))).map Grid.toRows)
private def box17503_9_gram1623_run0 : Option (Grid 11) := box17503_9_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1623_run0_eq : (box17503_9_gram1622_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081)) = box17503_9_gram1623_run0 := by decide +kernel

private theorem box17503_9_gram1623_run : box17503_9_gram1622_left.bind (run row17503Orientation.signs 4 0x51a454a151a4a081) = box17503_9_gram1623_run0 :=
  box17503_9_gram1623_run0_eq

private def box17503_9_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1623_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1623_left : Option (Grid 11) := box17503_9_gram1623_leftRows.map Grid.ofRows
private theorem box17503_9_gram1623_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1623_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1623_left := by decide +kernel

private def box17503_9_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1623_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1623_right : Option (Grid 11) := box17503_9_gram1623_rightRows.map Grid.ofRows
private theorem box17503_9_gram1623_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1623_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1623_right := by decide +kernel

private def box17503_9_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1623_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8))).map Grid.toRows)
private def box17503_9_gram1624_run0 : Option (Grid 11) := box17503_9_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1624_run0_eq : (box17503_9_gram1623_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8)) = box17503_9_gram1624_run0 := by decide +kernel

private theorem box17503_9_gram1624_run : box17503_9_gram1623_left.bind (run row17503Orientation.signs 7 0xa28582a0a28582a050a1a25151a8) = box17503_9_gram1624_run0 :=
  box17503_9_gram1624_run0_eq

private def box17503_9_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1624_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1624_left : Option (Grid 11) := box17503_9_gram1624_leftRows.map Grid.ofRows
private theorem box17503_9_gram1624_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1624_run0 0 0 1 8 (137542440410966) false = box17503_9_gram1624_left := by decide +kernel

private def box17503_9_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1624_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1624_right : Option (Grid 11) := box17503_9_gram1624_rightRows.map Grid.ofRows
private theorem box17503_9_gram1624_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1624_run0 0 0 1 8 (137542440410966) true = box17503_9_gram1624_right := by decide +kernel

private def box17503_9_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1624_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1625_run0 : Option (Grid 11) := box17503_9_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1625_run0_eq : (box17503_9_gram1624_left.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a140a1a381a081)) = box17503_9_gram1625_run0 := by decide +kernel

private def box17503_9_gram1625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1625_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381))).map Grid.toRows)
private def box17503_9_gram1625_run8 : Option (Grid 11) := box17503_9_gram1625_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1625_run8_eq : (box17503_9_gram1625_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a2859285a943954354a1a98193814381)) = box17503_9_gram1625_run8 := by decide +kernel

private def box17503_9_gram1625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1625_run8.bind (run row17503Orientation.signs 3 0x8094905292a8))).map Grid.toRows)
private def box17503_9_gram1625_run16 : Option (Grid 11) := box17503_9_gram1625_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1625_run16_eq : (box17503_9_gram1625_run8.bind (run row17503Orientation.signs 3 0x8094905292a8)) = box17503_9_gram1625_run16 := by decide +kernel

private theorem box17503_9_gram1625_run : box17503_9_gram1624_left.bind (run row17503Orientation.signs 19 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a140a1a381a081) = box17503_9_gram1625_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a140a1a381a081 box17503_9_gram1625_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a8a2859285a943954354a1a98193814381 box17503_9_gram1625_run8_eq (box17503_9_gram1625_run16_eq))

def box17503_9_gram1625 : Tree 11 := .close 19 0x8094905292a8a2859285a943954354a1a9819381438182a053a850a8918484a140a1a381a081
private theorem box17503_9_gram1625_checked : box17503_9_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1624_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1625_run (by decide +kernel)

private def box17503_9_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1624_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1626_run0 : Option (Grid 11) := box17503_9_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1626_run0_eq : (box17503_9_gram1624_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031)) = box17503_9_gram1626_run0 := by decide +kernel

private def box17503_9_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1626_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1a981938143814081903182a0))).map Grid.toRows)
private def box17503_9_gram1626_run8 : Option (Grid 11) := box17503_9_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1626_run8_eq : (box17503_9_gram1626_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a2859285a943954354a1a981938143814081903182a0)) = box17503_9_gram1626_run8 := by decide +kernel

private def box17503_9_gram1626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1626_run8.bind (run row17503Orientation.signs 7 0x40988094905292a8a2859285a943))).map Grid.toRows)
private def box17503_9_gram1626_run16 : Option (Grid 11) := box17503_9_gram1626_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1626_run16_eq : (box17503_9_gram1626_run8.bind (run row17503Orientation.signs 7 0x40988094905292a8a2859285a943)) = box17503_9_gram1626_run16 := by decide +kernel

private theorem box17503_9_gram1626_run : box17503_9_gram1624_right.bind (run row17503Orientation.signs 23 0x40988094905292a8a2859285a943954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031) = box17503_9_gram1626_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094905292a8a2859285a943954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031 box17503_9_gram1626_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905292a8a2859285a943954354a1a981938143814081903182a0 box17503_9_gram1626_run8_eq (box17503_9_gram1626_run16_eq))

def box17503_9_gram1626 : Tree 11 := .close 23 0x40988094905292a8a2859285a943954354a1a981938143814081903182a053a850a8918484a1a3819381a0818031
private theorem box17503_9_gram1626_checked : box17503_9_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1624_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1626_run (by decide +kernel)

def box17503_9_gram1624 : Tree 11 := .split 7 0xa28582a0a28582a050a1a25151a8 1 8 (137542440410966) box17503_9_gram1625 box17503_9_gram1626
private theorem box17503_9_gram1624_checked : box17503_9_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1623_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1624_run box17503_9_gram1624_left_eq box17503_9_gram1624_right_eq box17503_9_gram1625_checked box17503_9_gram1626_checked

private def box17503_9_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1623_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a150a1a2519041a31051a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram1627_run0 : Option (Grid 11) := box17503_9_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1627_run0_eq : (box17503_9_gram1623_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a150a1a2519041a31051a8918484a1a081)) = box17503_9_gram1627_run0 := by decide +kernel

private def box17503_9_gram1627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1627_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a1))).map Grid.toRows)
private def box17503_9_gram1627_run8 : Option (Grid 11) := box17503_9_gram1627_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1627_run8_eq : (box17503_9_gram1627_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a053a854a1)) = box17503_9_gram1627_run8 := by decide +kernel

private theorem box17503_9_gram1627_run : box17503_9_gram1623_right.bind (run row17503Orientation.signs 16 0xa28582a0a28582a0a28582a053a854a150a1a2519041a31051a8918484a1a081) = box17503_9_gram1627_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a053a854a150a1a2519041a31051a8918484a1a081 box17503_9_gram1627_run0_eq (box17503_9_gram1627_run8_eq)

private def box17503_9_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1627_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1627_left : Option (Grid 11) := box17503_9_gram1627_leftRows.map Grid.ofRows
private theorem box17503_9_gram1627_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1627_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1627_left := by decide +kernel

private def box17503_9_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1627_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1627_right : Option (Grid 11) := box17503_9_gram1627_rightRows.map Grid.ofRows
private theorem box17503_9_gram1627_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1627_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1627_right := by decide +kernel

private def box17503_9_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1627_left.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a832a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1628_run0 : Option (Grid 11) := box17503_9_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1628_run0_eq : (box17503_9_gram1627_left.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a832a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031)) = box17503_9_gram1628_run0 := by decide +kernel

private def box17503_9_gram1628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1628_run0.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a832a8a28592a3a943a98193814381))).map Grid.toRows)
private def box17503_9_gram1628_run8 : Option (Grid 11) := box17503_9_gram1628_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1628_run8_eq : (box17503_9_gram1628_run0.bind (run row17503Orientation.signs 8 0x93213280213082a932a993a892a832a8a28592a3a943a98193814381)) = box17503_9_gram1628_run8 := by decide +kernel

private def box17503_9_gram1628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1628_run8.bind (run row17503Orientation.signs 6 0x93213280213082a932a993a8))).map Grid.toRows)
private def box17503_9_gram1628_run16 : Option (Grid 11) := box17503_9_gram1628_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1628_run16_eq : (box17503_9_gram1628_run8.bind (run row17503Orientation.signs 6 0x93213280213082a932a993a8)) = box17503_9_gram1628_run16 := by decide +kernel

private theorem box17503_9_gram1628_run : box17503_9_gram1627_left.bind (run row17503Orientation.signs 22 0x93213280213082a932a993a892a832a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031) = box17503_9_gram1628_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93213280213082a932a993a892a832a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031 box17503_9_gram1628_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93213280213082a932a993a892a832a8a28592a3a943a98193814381 box17503_9_gram1628_run8_eq (box17503_9_gram1628_run16_eq))

def box17503_9_gram1628 : Tree 11 := .close 22 0x93213280213082a932a993a892a832a8a28592a3a943a9819381438182a04310918484a140a1a381a0818031
private theorem box17503_9_gram1628_checked : box17503_9_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1627_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1628_run (by decide +kernel)

private def box17503_9_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1627_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954384a140a1a981a381938143818031))).map Grid.toRows)
private def box17503_9_gram1629_run0 : Option (Grid 11) := box17503_9_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1629_run0_eq : (box17503_9_gram1627_right.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943954384a140a1a981a381938143818031)) = box17503_9_gram1629_run0 := by decide +kernel

private def box17503_9_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1629_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943))).map Grid.toRows)
private def box17503_9_gram1629_run8 : Option (Grid 11) := box17503_9_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1629_run8_eq : (box17503_9_gram1629_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a890a850a89285a943)) = box17503_9_gram1629_run8 := by decide +kernel

private def box17503_9_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1629_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1629_run16 : Option (Grid 11) := box17503_9_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1629_run16_eq : (box17503_9_gram1629_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1629_run16 := by decide +kernel

private theorem box17503_9_gram1629_run : box17503_9_gram1627_right.bind (run row17503Orientation.signs 17 0x80944093905293a892a890a850a89285a943954384a140a1a981a381938143818031) = box17503_9_gram1629_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80944093905293a892a890a850a89285a943954384a140a1a981a381938143818031 box17503_9_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905293a892a890a850a89285a943 box17503_9_gram1629_run8_eq (box17503_9_gram1629_run16_eq))

def box17503_9_gram1629 : Tree 11 := .close 17 0x80944093905293a892a890a850a89285a943954384a140a1a981a381938143818031
private theorem box17503_9_gram1629_checked : box17503_9_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1627_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1629_run (by decide +kernel)

def box17503_9_gram1627 : Tree 11 := .split 16 0xa28582a0a28582a0a28582a053a854a150a1a2519041a31051a8918484a1a081 1 8 (137542440410966) box17503_9_gram1628 box17503_9_gram1629
private theorem box17503_9_gram1627_checked : box17503_9_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1623_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1627_run box17503_9_gram1627_left_eq box17503_9_gram1627_right_eq box17503_9_gram1628_checked box17503_9_gram1629_checked

def box17503_9_gram1623 : Tree 11 := .split 4 0x51a454a151a4a081 8 10 (-35052199176745) box17503_9_gram1624 box17503_9_gram1627
private theorem box17503_9_gram1623_checked : box17503_9_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1622_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1623_run box17503_9_gram1623_left_eq box17503_9_gram1623_right_eq box17503_9_gram1624_checked box17503_9_gram1627_checked

private def box17503_9_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1622_right.bind (run row17503Orientation.signs 5 0x51a454a151a4a041a031))).map Grid.toRows)
private def box17503_9_gram1630_run0 : Option (Grid 11) := box17503_9_gram1630_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1630_run0_eq : (box17503_9_gram1622_right.bind (run row17503Orientation.signs 5 0x51a454a151a4a041a031)) = box17503_9_gram1630_run0 := by decide +kernel

private theorem box17503_9_gram1630_run : box17503_9_gram1622_right.bind (run row17503Orientation.signs 5 0x51a454a151a4a041a031) = box17503_9_gram1630_run0 :=
  box17503_9_gram1630_run0_eq

private def box17503_9_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1630_run0 0 0 8 10 (-35052199176745) false).map Grid.toRows)
private def box17503_9_gram1630_left : Option (Grid 11) := box17503_9_gram1630_leftRows.map Grid.ofRows
private theorem box17503_9_gram1630_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1630_run0 0 0 8 10 (-35052199176745) false = box17503_9_gram1630_left := by decide +kernel

private def box17503_9_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1630_run0 0 0 8 10 (-35052199176745) true).map Grid.toRows)
private def box17503_9_gram1630_right : Option (Grid 11) := box17503_9_gram1630_rightRows.map Grid.ofRows
private theorem box17503_9_gram1630_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1630_run0 0 0 8 10 (-35052199176745) true = box17503_9_gram1630_right := by decide +kernel

private def box17503_9_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1630_left.bind (run row17503Orientation.signs 8 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a354a1a981a371a27151a891a4718387a1))).map Grid.toRows)
private def box17503_9_gram1631_run0 : Option (Grid 11) := box17503_9_gram1631_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1631_run0_eq : (box17503_9_gram1630_left.bind (run row17503Orientation.signs 8 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a354a1a981a371a27151a891a4718387a1)) = box17503_9_gram1631_run0 := by decide +kernel

private def box17503_9_gram1631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1631_run0.bind (run row17503Orientation.signs 8 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a3))).map Grid.toRows)
private def box17503_9_gram1631_run8 : Option (Grid 11) := box17503_9_gram1631_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1631_run8_eq : (box17503_9_gram1631_run0.bind (run row17503Orientation.signs 8 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a3)) = box17503_9_gram1631_run8 := by decide +kernel

private def box17503_9_gram1631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1631_run8.bind (run row17503Orientation.signs 4 0x91a4a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1631_run16 : Option (Grid 11) := box17503_9_gram1631_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1631_run16_eq : (box17503_9_gram1631_run8.bind (run row17503Orientation.signs 4 0x91a4a28582a0a285)) = box17503_9_gram1631_run16 := by decide +kernel

private theorem box17503_9_gram1631_run : box17503_9_gram1630_left.bind (run row17503Orientation.signs 20 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a354a1a981a371a27151a891a4718387a1) = box17503_9_gram1631_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a354a1a981a371a27151a891a4718387a1 box17503_9_gram1631_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a3 box17503_9_gram1631_run8_eq (box17503_9_gram1631_run16_eq))

private def box17503_9_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1631_run16 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1631_left : Option (Grid 11) := box17503_9_gram1631_leftRows.map Grid.ofRows
private theorem box17503_9_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1631_run16 0 0 1 8 (137542440410966) false = box17503_9_gram1631_left := by decide +kernel

private def box17503_9_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1631_run16 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1631_right : Option (Grid 11) := box17503_9_gram1631_rightRows.map Grid.ofRows
private theorem box17503_9_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1631_run16 0 0 1 8 (137542440410966) true = box17503_9_gram1631_right := by decide +kernel

private def box17503_9_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1631_left.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a285928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1632_run0 : Option (Grid 11) := box17503_9_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1632_run0_eq : (box17503_9_gram1631_left.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a285928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031)) = box17503_9_gram1632_run0 := by decide +kernel

private def box17503_9_gram1632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1632_run0.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a285928595a3a943a9819381438140819041))).map Grid.toRows)
private def box17503_9_gram1632_run8 : Option (Grid 11) := box17503_9_gram1632_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1632_run8_eq : (box17503_9_gram1632_run0.bind (run row17503Orientation.signs 8 0x40988094905292a890a8a285928595a3a943a9819381438140819041)) = box17503_9_gram1632_run8 := by decide +kernel

private def box17503_9_gram1632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1632_run8.bind (run row17503Orientation.signs 6 0x40988094905292a890a8a285))).map Grid.toRows)
private def box17503_9_gram1632_run16 : Option (Grid 11) := box17503_9_gram1632_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1632_run16_eq : (box17503_9_gram1632_run8.bind (run row17503Orientation.signs 6 0x40988094905292a890a8a285)) = box17503_9_gram1632_run16 := by decide +kernel

private theorem box17503_9_gram1632_run : box17503_9_gram1631_left.bind (run row17503Orientation.signs 22 0x40988094905292a890a8a285928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031) = box17503_9_gram1632_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40988094905292a890a8a285928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031 box17503_9_gram1632_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40988094905292a890a8a285928595a3a943a9819381438140819041 box17503_9_gram1632_run8_eq (box17503_9_gram1632_run16_eq))

def box17503_9_gram1632 : Tree 11 := .close 22 0x40988094905292a890a8a285928595a3a943a981938143814081904182a053a850a8918484a1a381a0818031
private theorem box17503_9_gram1632_checked : box17503_9_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1631_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1632_run (by decide +kernel)

private def box17503_9_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1631_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183a94387a184a1a981a38193814381a081))).map Grid.toRows)
private def box17503_9_gram1633_run0 : Option (Grid 11) := box17503_9_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1633_run0_eq : (box17503_9_gram1631_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183a94387a184a1a981a38193814381a081)) = box17503_9_gram1633_run0 := by decide +kernel

private def box17503_9_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1633_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183))).map Grid.toRows)
private def box17503_9_gram1633_run8 : Option (Grid 11) := box17503_9_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1633_run8_eq : (box17503_9_gram1633_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183)) = box17503_9_gram1633_run8 := by decide +kernel

private def box17503_9_gram1633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1633_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3))).map Grid.toRows)
private def box17503_9_gram1633_run16 : Option (Grid 11) := box17503_9_gram1633_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1633_run16_eq : (box17503_9_gram1633_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3)) = box17503_9_gram1633_run16 := by decide +kernel

private def box17503_9_gram1633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1633_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram1633_run24 : Option (Grid 11) := box17503_9_gram1633_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1633_run24_eq : (box17503_9_gram1633_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram1633_run24 := by decide +kernel

private theorem box17503_9_gram1633_run : box17503_9_gram1631_right.bind (run row17503Orientation.signs 25 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183a94387a184a1a981a38193814381a081) = box17503_9_gram1633_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183a94387a184a1a981a38193814381a081 box17503_9_gram1633_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183 box17503_9_gram1633_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a993a821988295a28591a495a392a3 box17503_9_gram1633_run16_eq (box17503_9_gram1633_run24_eq)))

def box17503_9_gram1633 : Tree 11 := .close 25 0x312032a993a821988295a28591a495a392a3a9434381a37182a093a853a891a87183a94387a184a1a981a38193814381a081
private theorem box17503_9_gram1633_checked : box17503_9_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1631_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1633_run (by decide +kernel)

def box17503_9_gram1631 : Tree 11 := .split 20 0x91a4a28582a0a28550a1a98182a0a28582a091a451a487a354a1a981a371a27151a891a4718387a1 1 8 (137542440410966) box17503_9_gram1632 box17503_9_gram1633
private theorem box17503_9_gram1631_checked : box17503_9_gram1631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1630_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1631_run box17503_9_gram1631_left_eq box17503_9_gram1631_right_eq box17503_9_gram1632_checked box17503_9_gram1633_checked

private def box17503_9_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1630_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a454a151a454a151a8a081))).map Grid.toRows)
private def box17503_9_gram1634_run0 : Option (Grid 11) := box17503_9_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1634_run0_eq : (box17503_9_gram1630_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a454a151a454a151a8a081)) = box17503_9_gram1634_run0 := by decide +kernel

private def box17503_9_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1634_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1634_run8 : Option (Grid 11) := box17503_9_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1634_run8_eq : (box17503_9_gram1634_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_9_gram1634_run8 := by decide +kernel

private theorem box17503_9_gram1634_run : box17503_9_gram1630_right.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a25151a454a151a454a151a8a081) = box17503_9_gram1634_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a25151a454a151a454a151a8a081 box17503_9_gram1634_run0_eq (box17503_9_gram1634_run8_eq)

private def box17503_9_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1634_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1634_left : Option (Grid 11) := box17503_9_gram1634_leftRows.map Grid.ofRows
private theorem box17503_9_gram1634_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1634_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1634_left := by decide +kernel

private def box17503_9_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1634_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1634_right : Option (Grid 11) := box17503_9_gram1634_rightRows.map Grid.ofRows
private theorem box17503_9_gram1634_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1634_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1634_right := by decide +kernel

private def box17503_9_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1634_left.bind (run row17503Orientation.signs 8 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a850a850a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1635_run0 : Option (Grid 11) := box17503_9_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1635_run0_eq : (box17503_9_gram1634_left.bind (run row17503Orientation.signs 8 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a850a850a4918484a140a1a381a0818031)) = box17503_9_gram1635_run0 := by decide +kernel

private def box17503_9_gram1635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1635_run0.bind (run row17503Orientation.signs 8 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a8))).map Grid.toRows)
private def box17503_9_gram1635_run8 : Option (Grid 11) := box17503_9_gram1635_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1635_run8_eq : (box17503_9_gram1635_run0.bind (run row17503Orientation.signs 8 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a8)) = box17503_9_gram1635_run8 := by decide +kernel

private def box17503_9_gram1635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1635_run8.bind (run row17503Orientation.signs 6 0x905292a890a8a28595a392a3))).map Grid.toRows)
private def box17503_9_gram1635_run16 : Option (Grid 11) := box17503_9_gram1635_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1635_run16_eq : (box17503_9_gram1635_run8.bind (run row17503Orientation.signs 6 0x905292a890a8a28595a392a3)) = box17503_9_gram1635_run16 := by decide +kernel

private theorem box17503_9_gram1635_run : box17503_9_gram1634_left.bind (run row17503Orientation.signs 22 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a850a850a4918484a140a1a381a0818031) = box17503_9_gram1635_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a850a850a4918484a140a1a381a0818031 box17503_9_gram1635_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a8 box17503_9_gram1635_run8_eq (box17503_9_gram1635_run16_eq))

def box17503_9_gram1635 : Tree 11 := .close 22 0x905292a890a8a28595a392a3a943a98193814381904182a032a053a850a850a4918484a140a1a381a0818031
private theorem box17503_9_gram1635_checked : box17503_9_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1634_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1635_run (by decide +kernel)

private def box17503_9_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1634_right.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a89184a08384a140a1a381438150818031))).map Grid.toRows)
private def box17503_9_gram1636_run0 : Option (Grid 11) := box17503_9_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1636_run0_eq : (box17503_9_gram1634_right.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a89184a08384a140a1a381438150818031)) = box17503_9_gram1636_run0 := by decide +kernel

private def box17503_9_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1636_run0.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a8))).map Grid.toRows)
private def box17503_9_gram1636_run8 : Option (Grid 11) := box17503_9_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1636_run8_eq : (box17503_9_gram1636_run0.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a8)) = box17503_9_gram1636_run8 := by decide +kernel

private def box17503_9_gram1636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1636_run8.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a9439543))).map Grid.toRows)
private def box17503_9_gram1636_run16 : Option (Grid 11) := box17503_9_gram1636_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1636_run16_eq : (box17503_9_gram1636_run8.bind (run row17503Orientation.signs 8 0x841040989083905292a8a2859285a9439543)) = box17503_9_gram1636_run16 := by decide +kernel

private def box17503_9_gram1636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1636_run16.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_9_gram1636_run24 : Option (Grid 11) := box17503_9_gram1636_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1636_run24_eq : (box17503_9_gram1636_run16.bind (run row17503Orientation.signs 1 0x8410)) = box17503_9_gram1636_run24 := by decide +kernel

private theorem box17503_9_gram1636_run : box17503_9_gram1634_right.bind (run row17503Orientation.signs 25 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a89184a08384a140a1a381438150818031) = box17503_9_gram1636_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a89184a08384a140a1a381438150818031 box17503_9_gram1636_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a8 box17503_9_gram1636_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x841040989083905292a8a2859285a9439543 box17503_9_gram1636_run16_eq (box17503_9_gram1636_run24_eq)))

def box17503_9_gram1636 : Tree 11 := .close 25 0x841040989083905292a8a2859285a943954354a1a981938182a053a891a851a850a89184a08384a140a1a381438150818031
private theorem box17503_9_gram1636_checked : box17503_9_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1634_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1636_run (by decide +kernel)

def box17503_9_gram1634 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a25151a454a151a454a151a8a081 1 8 (137542440410966) box17503_9_gram1635 box17503_9_gram1636
private theorem box17503_9_gram1634_checked : box17503_9_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1630_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1634_run box17503_9_gram1634_left_eq box17503_9_gram1634_right_eq box17503_9_gram1635_checked box17503_9_gram1636_checked

def box17503_9_gram1630 : Tree 11 := .split 5 0x51a454a151a4a041a031 8 10 (-35052199176745) box17503_9_gram1631 box17503_9_gram1634
private theorem box17503_9_gram1630_checked : box17503_9_gram1630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1622_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1630_run box17503_9_gram1630_left_eq box17503_9_gram1630_right_eq box17503_9_gram1631_checked box17503_9_gram1634_checked

def box17503_9_gram1622 : Tree 11 := .split 3 0x84a0a0818031 1 10 (185942216481569) box17503_9_gram1623 box17503_9_gram1630
private theorem box17503_9_gram1622_checked : box17503_9_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1616_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1622_run box17503_9_gram1622_left_eq box17503_9_gram1622_right_eq box17503_9_gram1623_checked box17503_9_gram1630_checked

def box17503_9_gram1616 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram1617 box17503_9_gram1622
private theorem box17503_9_gram1616_checked : box17503_9_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1615_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1616_run box17503_9_gram1616_left_eq box17503_9_gram1616_right_eq box17503_9_gram1617_checked box17503_9_gram1622_checked

private def box17503_9_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1615_right.bind (run row17503Orientation.signs 3 0x53a840a184a0))).map Grid.toRows)
private def box17503_9_gram1637_run0 : Option (Grid 11) := box17503_9_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1637_run0_eq : (box17503_9_gram1615_right.bind (run row17503Orientation.signs 3 0x53a840a184a0)) = box17503_9_gram1637_run0 := by decide +kernel

private theorem box17503_9_gram1637_run : box17503_9_gram1615_right.bind (run row17503Orientation.signs 3 0x53a840a184a0) = box17503_9_gram1637_run0 :=
  box17503_9_gram1637_run0_eq

private def box17503_9_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1637_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram1637_left : Option (Grid 11) := box17503_9_gram1637_leftRows.map Grid.ofRows
private theorem box17503_9_gram1637_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1637_run0 0 0 1 8 (125347651575098) false = box17503_9_gram1637_left := by decide +kernel

private def box17503_9_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1637_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram1637_right : Option (Grid 11) := box17503_9_gram1637_rightRows.map Grid.ofRows
private theorem box17503_9_gram1637_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1637_run0 0 0 1 8 (125347651575098) true = box17503_9_gram1637_right := by decide +kernel

private def box17503_9_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1637_left.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a4918440314381904184a054a050a8a0818031))).map Grid.toRows)
private def box17503_9_gram1638_run0 : Option (Grid 11) := box17503_9_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1638_run0_eq : (box17503_9_gram1637_left.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a4918440314381904184a054a050a8a0818031)) = box17503_9_gram1638_run0 := by decide +kernel

private def box17503_9_gram1638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1638_run0.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a49184))).map Grid.toRows)
private def box17503_9_gram1638_run8 : Option (Grid 11) := box17503_9_gram1638_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1638_run8_eq : (box17503_9_gram1638_run0.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a49184)) = box17503_9_gram1638_run8 := by decide +kernel

private def box17503_9_gram1638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1638_run8.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a043109381))).map Grid.toRows)
private def box17503_9_gram1638_run16 : Option (Grid 11) := box17503_9_gram1638_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1638_run16_eq : (box17503_9_gram1638_run8.bind (run row17503Orientation.signs 8 0x50a44381403184a054a0431093a8a9434381403184a043109381)) = box17503_9_gram1638_run16 := by decide +kernel

private def box17503_9_gram1638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1638_run16.bind (run row17503Orientation.signs 5 0x50a44381403184a054a0))).map Grid.toRows)
private def box17503_9_gram1638_run24 : Option (Grid 11) := box17503_9_gram1638_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1638_run24_eq : (box17503_9_gram1638_run16.bind (run row17503Orientation.signs 5 0x50a44381403184a054a0)) = box17503_9_gram1638_run24 := by decide +kernel

private theorem box17503_9_gram1638_run : box17503_9_gram1637_left.bind (run row17503Orientation.signs 29 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a4918440314381904184a054a050a8a0818031) = box17503_9_gram1638_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a4918440314381904184a054a050a8a0818031 box17503_9_gram1638_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a49184 box17503_9_gram1638_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x50a44381403184a054a0431093a8a9434381403184a043109381 box17503_9_gram1638_run16_eq (box17503_9_gram1638_run24_eq)))

private def box17503_9_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1638_run24 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1638_left : Option (Grid 11) := box17503_9_gram1638_leftRows.map Grid.ofRows
private theorem box17503_9_gram1638_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1638_run24 0 0 1 10 (185942216481569) false = box17503_9_gram1638_left := by decide +kernel

private def box17503_9_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1638_run24 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1638_right : Option (Grid 11) := box17503_9_gram1638_rightRows.map Grid.ofRows
private theorem box17503_9_gram1638_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1638_run24 0 0 1 10 (185942216481569) true = box17503_9_gram1638_right := by decide +kernel

private def box17503_9_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1638_left.bind (run row17503Orientation.signs 8 0x40988094905284319231403132a09580a250431090a850a49184a943403154a0438184a0a31095a850a8a981a081))).map Grid.toRows)
private def box17503_9_gram1639_run0 : Option (Grid 11) := box17503_9_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1639_run0_eq : (box17503_9_gram1638_left.bind (run row17503Orientation.signs 8 0x40988094905284319231403132a09580a250431090a850a49184a943403154a0438184a0a31095a850a8a981a081)) = box17503_9_gram1639_run0 := by decide +kernel

private def box17503_9_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1639_run0.bind (run row17503Orientation.signs 8 0x40988094905284319231403132a09580a250431090a850a49184a9434031))).map Grid.toRows)
private def box17503_9_gram1639_run8 : Option (Grid 11) := box17503_9_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1639_run8_eq : (box17503_9_gram1639_run0.bind (run row17503Orientation.signs 8 0x40988094905284319231403132a09580a250431090a850a49184a9434031)) = box17503_9_gram1639_run8 := by decide +kernel

private def box17503_9_gram1639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1639_run8.bind (run row17503Orientation.signs 7 0x40988094905284319231403132a0))).map Grid.toRows)
private def box17503_9_gram1639_run16 : Option (Grid 11) := box17503_9_gram1639_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1639_run16_eq : (box17503_9_gram1639_run8.bind (run row17503Orientation.signs 7 0x40988094905284319231403132a0)) = box17503_9_gram1639_run16 := by decide +kernel

private theorem box17503_9_gram1639_run : box17503_9_gram1638_left.bind (run row17503Orientation.signs 23 0x40988094905284319231403132a09580a250431090a850a49184a943403154a0438184a0a31095a850a8a981a081) = box17503_9_gram1639_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x40988094905284319231403132a09580a250431090a850a49184a943403154a0438184a0a31095a850a8a981a081 box17503_9_gram1639_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x40988094905284319231403132a09580a250431090a850a49184a9434031 box17503_9_gram1639_run8_eq (box17503_9_gram1639_run16_eq))

def box17503_9_gram1639 : Tree 11 := .close 23 0x40988094905284319231403132a09580a250431090a850a49184a943403154a0438184a0a31095a850a8a981a081
private theorem box17503_9_gram1639_checked : box17503_9_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1638_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1639_run (by decide +kernel)

private def box17503_9_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1638_right.bind (run row17503Orientation.signs 8 0x431040989052438184319231403184a032a09580a310431091a890a850a850a4a293a943a341a041403154a04310))).map Grid.toRows)
private def box17503_9_gram1640_run0 : Option (Grid 11) := box17503_9_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1640_run0_eq : (box17503_9_gram1638_right.bind (run row17503Orientation.signs 8 0x431040989052438184319231403184a032a09580a310431091a890a850a850a4a293a943a341a041403154a04310)) = box17503_9_gram1640_run0 := by decide +kernel

private def box17503_9_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1640_run0.bind (run row17503Orientation.signs 8 0x431040989052438184319231403184a032a09580a310431091a890a850a8))).map Grid.toRows)
private def box17503_9_gram1640_run8 : Option (Grid 11) := box17503_9_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1640_run8_eq : (box17503_9_gram1640_run0.bind (run row17503Orientation.signs 8 0x431040989052438184319231403184a032a09580a310431091a890a850a8)) = box17503_9_gram1640_run8 := by decide +kernel

private def box17503_9_gram1640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1640_run8.bind (run row17503Orientation.signs 7 0x4310409890524381843192314031))).map Grid.toRows)
private def box17503_9_gram1640_run16 : Option (Grid 11) := box17503_9_gram1640_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1640_run16_eq : (box17503_9_gram1640_run8.bind (run row17503Orientation.signs 7 0x4310409890524381843192314031)) = box17503_9_gram1640_run16 := by decide +kernel

private theorem box17503_9_gram1640_run : box17503_9_gram1638_right.bind (run row17503Orientation.signs 23 0x431040989052438184319231403184a032a09580a310431091a890a850a850a4a293a943a341a041403154a04310) = box17503_9_gram1640_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x431040989052438184319231403184a032a09580a310431091a890a850a850a4a293a943a341a041403154a04310 box17503_9_gram1640_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x431040989052438184319231403184a032a09580a310431091a890a850a8 box17503_9_gram1640_run8_eq (box17503_9_gram1640_run16_eq))

def box17503_9_gram1640 : Tree 11 := .close 23 0x431040989052438184319231403184a032a09580a310431091a890a850a850a4a293a943a341a041403154a04310
private theorem box17503_9_gram1640_checked : box17503_9_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1638_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1640_run (by decide +kernel)

def box17503_9_gram1638 : Tree 11 := .split 29 0x50a44381403184a054a0431093a8a9434381403184a0431093814381a941a341403184a0431050a4918440314381904184a054a050a8a0818031 1 10 (185942216481569) box17503_9_gram1639 box17503_9_gram1640
private theorem box17503_9_gram1638_checked : box17503_9_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1637_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1638_run box17503_9_gram1638_left_eq box17503_9_gram1638_right_eq box17503_9_gram1639_checked box17503_9_gram1640_checked

private def box17503_9_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1637_right.bind (run row17503Orientation.signs 6 0x90419184518384a1a0818031))).map Grid.toRows)
private def box17503_9_gram1641_run0 : Option (Grid 11) := box17503_9_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1641_run0_eq : (box17503_9_gram1637_right.bind (run row17503Orientation.signs 6 0x90419184518384a1a0818031)) = box17503_9_gram1641_run0 := by decide +kernel

private theorem box17503_9_gram1641_run : box17503_9_gram1637_right.bind (run row17503Orientation.signs 6 0x90419184518384a1a0818031) = box17503_9_gram1641_run0 :=
  box17503_9_gram1641_run0_eq

private def box17503_9_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1641_run0 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram1641_left : Option (Grid 11) := box17503_9_gram1641_leftRows.map Grid.ofRows
private theorem box17503_9_gram1641_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1641_run0 0 0 1 10 (185942216481569) false = box17503_9_gram1641_left := by decide +kernel

private def box17503_9_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1641_run0 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram1641_right : Option (Grid 11) := box17503_9_gram1641_rightRows.map Grid.ofRows
private theorem box17503_9_gram1641_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1641_run0 0 0 1 10 (185942216481569) true = box17503_9_gram1641_right := by decide +kernel

private def box17503_9_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1641_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a151a851a4918484a140a1a081))).map Grid.toRows)
private def box17503_9_gram1642_run0 : Option (Grid 11) := box17503_9_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1642_run0_eq : (box17503_9_gram1641_left.bind (run row17503Orientation.signs 8 0x82a0a25151a454a151a454a151a851a4918484a140a1a081)) = box17503_9_gram1642_run0 := by decide +kernel

private def box17503_9_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1642_run0.bind (run row17503Orientation.signs 4 0x82a0a25151a454a1))).map Grid.toRows)
private def box17503_9_gram1642_run8 : Option (Grid 11) := box17503_9_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1642_run8_eq : (box17503_9_gram1642_run0.bind (run row17503Orientation.signs 4 0x82a0a25151a454a1)) = box17503_9_gram1642_run8 := by decide +kernel

private theorem box17503_9_gram1642_run : box17503_9_gram1641_left.bind (run row17503Orientation.signs 12 0x82a0a25151a454a151a454a151a851a4918484a140a1a081) = box17503_9_gram1642_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a25151a454a151a454a151a851a4918484a140a1a081 box17503_9_gram1642_run0_eq (box17503_9_gram1642_run8_eq)

private def box17503_9_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1642_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1642_left : Option (Grid 11) := box17503_9_gram1642_leftRows.map Grid.ofRows
private theorem box17503_9_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1642_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1642_left := by decide +kernel

private def box17503_9_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1642_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1642_right : Option (Grid 11) := box17503_9_gram1642_rightRows.map Grid.ofRows
private theorem box17503_9_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1642_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1642_right := by decide +kernel

private def box17503_9_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1642_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a042a0a28582a0a28582a095a8a285))).map Grid.toRows)
private def box17503_9_gram1643_run0 : Option (Grid 11) := box17503_9_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1643_run0_eq : (box17503_9_gram1642_left.bind (run row17503Orientation.signs 8 0x32a8a28582a0a28582a042a0a28582a0a28582a095a8a285)) = box17503_9_gram1643_run0 := by decide +kernel

private def box17503_9_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1643_run0.bind (run row17503Orientation.signs 4 0x32a8a28582a0a285))).map Grid.toRows)
private def box17503_9_gram1643_run8 : Option (Grid 11) := box17503_9_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1643_run8_eq : (box17503_9_gram1643_run0.bind (run row17503Orientation.signs 4 0x32a8a28582a0a285)) = box17503_9_gram1643_run8 := by decide +kernel

private theorem box17503_9_gram1643_run : box17503_9_gram1642_left.bind (run row17503Orientation.signs 12 0x32a8a28582a0a28582a042a0a28582a0a28582a095a8a285) = box17503_9_gram1643_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x32a8a28582a0a28582a042a0a28582a0a28582a095a8a285 box17503_9_gram1643_run0_eq (box17503_9_gram1643_run8_eq)

private def box17503_9_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1643_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1643_left : Option (Grid 11) := box17503_9_gram1643_leftRows.map Grid.ofRows
private theorem box17503_9_gram1643_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1643_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1643_left := by decide +kernel

private def box17503_9_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1643_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1643_right : Option (Grid 11) := box17503_9_gram1643_rightRows.map Grid.ofRows
private theorem box17503_9_gram1643_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1643_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1643_right := by decide +kernel

private def box17503_9_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1643_left.bind (run row17503Orientation.signs 8 0x809490524081923184a021a095803240431050a8429850a49184908492a384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1644_run0 : Option (Grid 11) := box17503_9_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1644_run0_eq : (box17503_9_gram1643_left.bind (run row17503Orientation.signs 8 0x809490524081923184a021a095803240431050a8429850a49184908492a384a140a1a981a38193814381a0818031)) = box17503_9_gram1644_run0 := by decide +kernel

private def box17503_9_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1644_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a021a095803240431050a8429850a49184908492a3))).map Grid.toRows)
private def box17503_9_gram1644_run8 : Option (Grid 11) := box17503_9_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1644_run8_eq : (box17503_9_gram1644_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a021a095803240431050a8429850a49184908492a3)) = box17503_9_gram1644_run8 := by decide +kernel

private def box17503_9_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1644_run8.bind (run row17503Orientation.signs 7 0x809490524081923184a021a09580))).map Grid.toRows)
private def box17503_9_gram1644_run16 : Option (Grid 11) := box17503_9_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1644_run16_eq : (box17503_9_gram1644_run8.bind (run row17503Orientation.signs 7 0x809490524081923184a021a09580)) = box17503_9_gram1644_run16 := by decide +kernel

private theorem box17503_9_gram1644_run : box17503_9_gram1643_left.bind (run row17503Orientation.signs 23 0x809490524081923184a021a095803240431050a8429850a49184908492a384a140a1a981a38193814381a0818031) = box17503_9_gram1644_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490524081923184a021a095803240431050a8429850a49184908492a384a140a1a981a38193814381a0818031 box17503_9_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490524081923184a021a095803240431050a8429850a49184908492a3 box17503_9_gram1644_run8_eq (box17503_9_gram1644_run16_eq))

def box17503_9_gram1644 : Tree 11 := .close 23 0x809490524081923184a021a095803240431050a8429850a49184908492a384a140a1a981a38193814381a0818031
private theorem box17503_9_gram1644_checked : box17503_9_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1643_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1644_run (by decide +kernel)

private def box17503_9_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1643_right.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1645_run0 : Option (Grid 11) := box17503_9_gram1645_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1645_run0_eq : (box17503_9_gram1643_right.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a94384a140a1a981a38193814381a0818031)) = box17503_9_gram1645_run0 := by decide +kernel

private def box17503_9_gram1645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1645_run0.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a943))).map Grid.toRows)
private def box17503_9_gram1645_run8 : Option (Grid 11) := box17503_9_gram1645_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1645_run8_eq : (box17503_9_gram1645_run0.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a943)) = box17503_9_gram1645_run8 := by decide +kernel

private def box17503_9_gram1645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1645_run8.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240))).map Grid.toRows)
private def box17503_9_gram1645_run16 : Option (Grid 11) := box17503_9_gram1645_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1645_run16_eq : (box17503_9_gram1645_run8.bind (run row17503Orientation.signs 8 0x21942154429391434392913242a192313240)) = box17503_9_gram1645_run16 := by decide +kernel

private def box17503_9_gram1645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1645_run16.bind (run row17503Orientation.signs 1 0x2194))).map Grid.toRows)
private def box17503_9_gram1645_run24 : Option (Grid 11) := box17503_9_gram1645_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1645_run24_eq : (box17503_9_gram1645_run16.bind (run row17503Orientation.signs 1 0x2194)) = box17503_9_gram1645_run24 := by decide +kernel

private theorem box17503_9_gram1645_run : box17503_9_gram1643_right.bind (run row17503Orientation.signs 25 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a94384a140a1a981a38193814381a0818031) = box17503_9_gram1645_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a94384a140a1a981a38193814381a0818031 box17503_9_gram1645_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a943 box17503_9_gram1645_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21942154429391434392913242a192313240 box17503_9_gram1645_run16_eq (box17503_9_gram1645_run24_eq)))

def box17503_9_gram1645 : Tree 11 := .close 25 0x21942154429391434392913242a192313240213032a993a8a2984298918492a3a94384a140a1a981a38193814381a0818031
private theorem box17503_9_gram1645_checked : box17503_9_gram1645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1643_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1645_run (by decide +kernel)

def box17503_9_gram1643 : Tree 11 := .split 12 0x32a8a28582a0a28582a042a0a28582a0a28582a095a8a285 1 8 (137542440410966) box17503_9_gram1644 box17503_9_gram1645
private theorem box17503_9_gram1643_checked : box17503_9_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1642_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1643_run box17503_9_gram1643_left_eq box17503_9_gram1643_right_eq box17503_9_gram1644_checked box17503_9_gram1645_checked

private def box17503_9_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1642_right.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0a380431051a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_9_gram1646_run0 : Option (Grid 11) := box17503_9_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1646_run0_eq : (box17503_9_gram1642_right.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0a380431051a8a285918484a140a1a081)) = box17503_9_gram1646_run0 := by decide +kernel

private def box17503_9_gram1646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1646_run0.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0))).map Grid.toRows)
private def box17503_9_gram1646_run8 : Option (Grid 11) := box17503_9_gram1646_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1646_run8_eq : (box17503_9_gram1646_run0.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0)) = box17503_9_gram1646_run8 := by decide +kernel

private def box17503_9_gram1646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1646_run8.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a25121303285))).map Grid.toRows)
private def box17503_9_gram1646_run16 : Option (Grid 11) := box17503_9_gram1646_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1646_run16_eq : (box17503_9_gram1646_run8.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a25121303285)) = box17503_9_gram1646_run16 := by decide +kernel

private def box17503_9_gram1646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1646_run16.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0))).map Grid.toRows)
private def box17503_9_gram1646_run24 : Option (Grid 11) := box17503_9_gram1646_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1646_run24_eq : (box17503_9_gram1646_run16.bind (run row17503Orientation.signs 8 0x324042984251923182a0a251213032a0)) = box17503_9_gram1646_run24 := by decide +kernel

private theorem box17503_9_gram1646_run : box17503_9_gram1642_right.bind (run row17503Orientation.signs 32 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0a380431051a8a285918484a140a1a081) = box17503_9_gram1646_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0a380431051a8a285918484a140a1a081 box17503_9_gram1646_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0 box17503_9_gram1646_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x324042984251923182a0a251213032a0a251213032a051a454a1a25121303285 box17503_9_gram1646_run16_eq (box17503_9_gram1646_run24_eq)))

private def box17503_9_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1646_run24 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1646_left : Option (Grid 11) := box17503_9_gram1646_leftRows.map Grid.ofRows
private theorem box17503_9_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1646_run24 0 0 1 8 (137542440410966) false = box17503_9_gram1646_left := by decide +kernel

private def box17503_9_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1646_run24 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1646_right : Option (Grid 11) := box17503_9_gram1646_rightRows.map Grid.ofRows
private theorem box17503_9_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1646_run24 0 0 1 8 (137542440410966) true = box17503_9_gram1646_right := by decide +kernel

private def box17503_9_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1646_left.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a032a0a38093a89184a94384a1a981a381a081a25180312130))).map Grid.toRows)
private def box17503_9_gram1647_run0 : Option (Grid 11) := box17503_9_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1647_run0_eq : (box17503_9_gram1646_left.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a032a0a38093a89184a94384a1a981a381a081a25180312130)) = box17503_9_gram1647_run0 := by decide +kernel

private def box17503_9_gram1647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1647_run0.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a032a0a38093a89184))).map Grid.toRows)
private def box17503_9_gram1647_run8 : Option (Grid 11) := box17503_9_gram1647_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1647_run8_eq : (box17503_9_gram1647_run0.bind (run row17503Orientation.signs 8 0x40988094906260324081923184a032a0a38093a89184)) = box17503_9_gram1647_run8 := by decide +kernel

private def box17503_9_gram1647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1647_run8.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_9_gram1647_run16 : Option (Grid 11) := box17503_9_gram1647_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1647_run16_eq : (box17503_9_gram1647_run8.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_9_gram1647_run16 := by decide +kernel

private theorem box17503_9_gram1647_run : box17503_9_gram1646_left.bind (run row17503Orientation.signs 19 0x40988094906260324081923184a032a0a38093a89184a94384a1a981a381a081a25180312130) = box17503_9_gram1647_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x40988094906260324081923184a032a0a38093a89184a94384a1a981a381a081a25180312130 box17503_9_gram1647_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906260324081923184a032a0a38093a89184 box17503_9_gram1647_run8_eq (box17503_9_gram1647_run16_eq))

def box17503_9_gram1647 : Tree 11 := .close 19 0x40988094906260324081923184a032a0a38093a89184a94384a1a981a381a081a25180312130
private theorem box17503_9_gram1647_checked : box17503_9_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1646_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1647_run (by decide +kernel)

private def box17503_9_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1646_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9434381324093a842989184a94384a1a981a381))).map Grid.toRows)
private def box17503_9_gram1648_run0 : Option (Grid 11) := box17503_9_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1648_run0_eq : (box17503_9_gram1646_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9434381324093a842989184a94384a1a981a381)) = box17503_9_gram1648_run0 := by decide +kernel

private def box17503_9_gram1648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1648_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9434381))).map Grid.toRows)
private def box17503_9_gram1648_run8 : Option (Grid 11) := box17503_9_gram1648_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1648_run8_eq : (box17503_9_gram1648_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a82193a9434381)) = box17503_9_gram1648_run8 := by decide +kernel

private def box17503_9_gram1648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1648_run8.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_9_gram1648_run16 : Option (Grid 11) := box17503_9_gram1648_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1648_run16_eq : (box17503_9_gram1648_run8.bind (run row17503Orientation.signs 1 0x9062)) = box17503_9_gram1648_run16 := by decide +kernel

private theorem box17503_9_gram1648_run : box17503_9_gram1646_right.bind (run row17503Orientation.signs 17 0x9062603292312130321090a82193a9434381324093a842989184a94384a1a981a381) = box17503_9_gram1648_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9062603292312130321090a82193a9434381324093a842989184a94384a1a981a381 box17503_9_gram1648_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9062603292312130321090a82193a9434381 box17503_9_gram1648_run8_eq (box17503_9_gram1648_run16_eq))

def box17503_9_gram1648 : Tree 11 := .close 17 0x9062603292312130321090a82193a9434381324093a842989184a94384a1a981a381
private theorem box17503_9_gram1648_checked : box17503_9_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1646_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1648_run (by decide +kernel)

def box17503_9_gram1646 : Tree 11 := .split 32 0x324042984251923182a0a251213032a0a251213032a051a454a1a2512130328551a454a182a053a893814381a25184a0a380431051a8a285918484a140a1a081 1 8 (137542440410966) box17503_9_gram1647 box17503_9_gram1648
private theorem box17503_9_gram1646_checked : box17503_9_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1642_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1646_run box17503_9_gram1646_left_eq box17503_9_gram1646_right_eq box17503_9_gram1647_checked box17503_9_gram1648_checked

def box17503_9_gram1642 : Tree 11 := .split 12 0x82a0a25151a454a151a454a151a851a4918484a140a1a081 8 10 (-9903862959274) box17503_9_gram1643 box17503_9_gram1646
private theorem box17503_9_gram1642_checked : box17503_9_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1641_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1642_run box17503_9_gram1642_left_eq box17503_9_gram1642_right_eq box17503_9_gram1643_checked box17503_9_gram1646_checked

private def box17503_9_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1641_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a4918484a1a041))).map Grid.toRows)
private def box17503_9_gram1649_run0 : Option (Grid 11) := box17503_9_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1649_run0_eq : (box17503_9_gram1641_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a4918484a1a041)) = box17503_9_gram1649_run0 := by decide +kernel

private def box17503_9_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1649_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_9_gram1649_run8 : Option (Grid 11) := box17503_9_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1649_run8_eq : (box17503_9_gram1649_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_9_gram1649_run8 := by decide +kernel

private theorem box17503_9_gram1649_run : box17503_9_gram1641_right.bind (run row17503Orientation.signs 9 0xa25151a454a151a454a151a4918484a1a041) = box17503_9_gram1649_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25151a454a151a454a151a4918484a1a041 box17503_9_gram1649_run0_eq (box17503_9_gram1649_run8_eq)

private def box17503_9_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1649_run8 0 0 8 10 (-9903862959274) false).map Grid.toRows)
private def box17503_9_gram1649_left : Option (Grid 11) := box17503_9_gram1649_leftRows.map Grid.ofRows
private theorem box17503_9_gram1649_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1649_run8 0 0 8 10 (-9903862959274) false = box17503_9_gram1649_left := by decide +kernel

private def box17503_9_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1649_run8 0 0 8 10 (-9903862959274) true).map Grid.toRows)
private def box17503_9_gram1649_right : Option (Grid 11) := box17503_9_gram1649_rightRows.map Grid.ofRows
private theorem box17503_9_gram1649_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1649_run8 0 0 8 10 (-9903862959274) true = box17503_9_gram1649_right := by decide +kernel

private def box17503_9_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1649_left.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a095a851a8a28582a0))).map Grid.toRows)
private def box17503_9_gram1650_run0 : Option (Grid 11) := box17503_9_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1650_run0_eq : (box17503_9_gram1649_left.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a095a851a8a28582a0)) = box17503_9_gram1650_run0 := by decide +kernel

private def box17503_9_gram1650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1650_run0.bind (run row17503Orientation.signs 4 0xa28551a454a182a0))).map Grid.toRows)
private def box17503_9_gram1650_run8 : Option (Grid 11) := box17503_9_gram1650_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1650_run8_eq : (box17503_9_gram1650_run0.bind (run row17503Orientation.signs 4 0xa28551a454a182a0)) = box17503_9_gram1650_run8 := by decide +kernel

private theorem box17503_9_gram1650_run : box17503_9_gram1649_left.bind (run row17503Orientation.signs 12 0xa28551a454a182a0a28582a0a28582a095a851a8a28582a0) = box17503_9_gram1650_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28551a454a182a0a28582a0a28582a095a851a8a28582a0 box17503_9_gram1650_run0_eq (box17503_9_gram1650_run8_eq)

private def box17503_9_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1650_run8 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1650_left : Option (Grid 11) := box17503_9_gram1650_leftRows.map Grid.ofRows
private theorem box17503_9_gram1650_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1650_run8 0 0 1 8 (137542440410966) false = box17503_9_gram1650_left := by decide +kernel

private def box17503_9_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1650_run8 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1650_right : Option (Grid 11) := box17503_9_gram1650_rightRows.map Grid.ofRows
private theorem box17503_9_gram1650_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1650_run8 0 0 1 8 (137542440410966) true = box17503_9_gram1650_right := by decide +kernel

private def box17503_9_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1650_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_9_gram1651_run0 : Option (Grid 11) := box17503_9_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1651_run0_eq : (box17503_9_gram1650_left.bind (run row17503Orientation.signs 8 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031)) = box17503_9_gram1651_run0 := by decide +kernel

private def box17503_9_gram1651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1651_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3))).map Grid.toRows)
private def box17503_9_gram1651_run8 : Option (Grid 11) := box17503_9_gram1651_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1651_run8_eq : (box17503_9_gram1651_run0.bind (run row17503Orientation.signs 7 0x9052958092a890a850a850a492a3)) = box17503_9_gram1651_run8 := by decide +kernel

private theorem box17503_9_gram1651_run : box17503_9_gram1650_left.bind (run row17503Orientation.signs 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031) = box17503_9_gram1651_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031 box17503_9_gram1651_run0_eq (box17503_9_gram1651_run8_eq)

def box17503_9_gram1651 : Tree 11 := .close 15 0x9052958092a890a850a850a492a3a943a981a38193814381a08140818031
private theorem box17503_9_gram1651_checked : box17503_9_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1650_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1651_run (by decide +kernel)

private def box17503_9_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1650_right.bind (run row17503Orientation.signs 8 0x8094409390524081958093a892a890a850a892a3a943a981a38193814381a08150818031))).map Grid.toRows)
private def box17503_9_gram1652_run0 : Option (Grid 11) := box17503_9_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1652_run0_eq : (box17503_9_gram1650_right.bind (run row17503Orientation.signs 8 0x8094409390524081958093a892a890a850a892a3a943a981a38193814381a08150818031)) = box17503_9_gram1652_run0 := by decide +kernel

private def box17503_9_gram1652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1652_run0.bind (run row17503Orientation.signs 8 0x8094409390524081958093a892a890a850a892a3))).map Grid.toRows)
private def box17503_9_gram1652_run8 : Option (Grid 11) := box17503_9_gram1652_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1652_run8_eq : (box17503_9_gram1652_run0.bind (run row17503Orientation.signs 8 0x8094409390524081958093a892a890a850a892a3)) = box17503_9_gram1652_run8 := by decide +kernel

private def box17503_9_gram1652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1652_run8.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_9_gram1652_run16 : Option (Grid 11) := box17503_9_gram1652_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1652_run16_eq : (box17503_9_gram1652_run8.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_9_gram1652_run16 := by decide +kernel

private theorem box17503_9_gram1652_run : box17503_9_gram1650_right.bind (run row17503Orientation.signs 18 0x8094409390524081958093a892a890a850a892a3a943a981a38193814381a08150818031) = box17503_9_gram1652_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8094409390524081958093a892a890a850a892a3a943a981a38193814381a08150818031 box17503_9_gram1652_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8094409390524081958093a892a890a850a892a3 box17503_9_gram1652_run8_eq (box17503_9_gram1652_run16_eq))

def box17503_9_gram1652 : Tree 11 := .close 18 0x8094409390524081958093a892a890a850a892a3a943a981a38193814381a08150818031
private theorem box17503_9_gram1652_checked : box17503_9_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1650_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1652_run (by decide +kernel)

def box17503_9_gram1650 : Tree 11 := .split 12 0xa28551a454a182a0a28582a0a28582a095a851a8a28582a0 1 8 (137542440410966) box17503_9_gram1651 box17503_9_gram1652
private theorem box17503_9_gram1650_checked : box17503_9_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1649_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1650_run box17503_9_gram1650_left_eq box17503_9_gram1650_right_eq box17503_9_gram1651_checked box17503_9_gram1652_checked

private def box17503_9_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1649_right.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251a94153a851a8a285918484a1a081a380))).map Grid.toRows)
private def box17503_9_gram1653_run0 : Option (Grid 11) := box17503_9_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run0_eq : (box17503_9_gram1649_right.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251a94153a851a8a285918484a1a081a380)) = box17503_9_gram1653_run0 := by decide +kernel

private def box17503_9_gram1653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_run0.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251))).map Grid.toRows)
private def box17503_9_gram1653_run8 : Option (Grid 11) := box17503_9_gram1653_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run8_eq : (box17503_9_gram1653_run0.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251)) = box17503_9_gram1653_run8 := by decide +kernel

private def box17503_9_gram1653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_run8.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1))).map Grid.toRows)
private def box17503_9_gram1653_run16 : Option (Grid 11) := box17503_9_gram1653_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run16_eq : (box17503_9_gram1653_run8.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1)) = box17503_9_gram1653_run16 := by decide +kernel

private def box17503_9_gram1653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_run16.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a0))).map Grid.toRows)
private def box17503_9_gram1653_run24 : Option (Grid 11) := box17503_9_gram1653_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run24_eq : (box17503_9_gram1653_run16.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a0)) = box17503_9_gram1653_run24 := by decide +kernel

private def box17503_9_gram1653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_run24.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285))).map Grid.toRows)
private def box17503_9_gram1653_run32 : Option (Grid 11) := box17503_9_gram1653_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run32_eq : (box17503_9_gram1653_run24.bind (run row17503Orientation.signs 8 0x3285a25182a02130328551a454a1a25182a021303285)) = box17503_9_gram1653_run32 := by decide +kernel

private def box17503_9_gram1653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_run32.bind (run row17503Orientation.signs 3 0x3285a25182a0))).map Grid.toRows)
private def box17503_9_gram1653_run40 : Option (Grid 11) := box17503_9_gram1653_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1653_run40_eq : (box17503_9_gram1653_run32.bind (run row17503Orientation.signs 3 0x3285a25182a0)) = box17503_9_gram1653_run40 := by decide +kernel

private theorem box17503_9_gram1653_run : box17503_9_gram1649_right.bind (run row17503Orientation.signs 43 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251a94153a851a8a285918484a1a081a380) = box17503_9_gram1653_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251a94153a851a8a285918484a1a081a380 box17503_9_gram1653_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251 box17503_9_gram1653_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1 box17503_9_gram1653_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a0 box17503_9_gram1653_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x3285a25182a02130328551a454a1a25182a021303285 box17503_9_gram1653_run32_eq (box17503_9_gram1653_run40_eq)))))

private def box17503_9_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1653_run40 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram1653_left : Option (Grid 11) := box17503_9_gram1653_leftRows.map Grid.ofRows
private theorem box17503_9_gram1653_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1653_run40 0 0 1 8 (137542440410966) false = box17503_9_gram1653_left := by decide +kernel

private def box17503_9_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1653_run40 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram1653_right : Option (Grid 11) := box17503_9_gram1653_rightRows.map Grid.ofRows
private theorem box17503_9_gram1653_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1653_run40 0 0 1 8 (137542440410966) true = box17503_9_gram1653_right := by decide +kernel

private def box17503_9_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_left.bind (run row17503Orientation.signs 8 0x409880944093905243814081923184a032a09580213095a893a890a850a49184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_9_gram1654_run0 : Option (Grid 11) := box17503_9_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1654_run0_eq : (box17503_9_gram1653_left.bind (run row17503Orientation.signs 8 0x409880944093905243814081923184a032a09580213095a893a890a850a49184a94384a140a1a3814381a0818031)) = box17503_9_gram1654_run0 := by decide +kernel

private def box17503_9_gram1654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1654_run0.bind (run row17503Orientation.signs 8 0x409880944093905243814081923184a032a09580213095a893a890a850a4))).map Grid.toRows)
private def box17503_9_gram1654_run8 : Option (Grid 11) := box17503_9_gram1654_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1654_run8_eq : (box17503_9_gram1654_run0.bind (run row17503Orientation.signs 8 0x409880944093905243814081923184a032a09580213095a893a890a850a4)) = box17503_9_gram1654_run8 := by decide +kernel

private def box17503_9_gram1654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1654_run8.bind (run row17503Orientation.signs 7 0x4098809440939052438140819231))).map Grid.toRows)
private def box17503_9_gram1654_run16 : Option (Grid 11) := box17503_9_gram1654_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1654_run16_eq : (box17503_9_gram1654_run8.bind (run row17503Orientation.signs 7 0x4098809440939052438140819231)) = box17503_9_gram1654_run16 := by decide +kernel

private theorem box17503_9_gram1654_run : box17503_9_gram1653_left.bind (run row17503Orientation.signs 23 0x409880944093905243814081923184a032a09580213095a893a890a850a49184a94384a140a1a3814381a0818031) = box17503_9_gram1654_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x409880944093905243814081923184a032a09580213095a893a890a850a49184a94384a140a1a3814381a0818031 box17503_9_gram1654_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x409880944093905243814081923184a032a09580213095a893a890a850a4 box17503_9_gram1654_run8_eq (box17503_9_gram1654_run16_eq))

def box17503_9_gram1654 : Tree 11 := .close 23 0x409880944093905243814081923184a032a09580213095a893a890a850a49184a94384a140a1a3814381a0818031
private theorem box17503_9_gram1654_checked : box17503_9_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1653_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1654_run (by decide +kernel)

private def box17503_9_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1653_right.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a891a850a892855183a943954384a1a38153814381a0815081a251803182a02130))).map Grid.toRows)
private def box17503_9_gram1655_run0 : Option (Grid 11) := box17503_9_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1655_run0_eq : (box17503_9_gram1653_right.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a891a850a892855183a943954384a1a38153814381a0815081a251803182a02130)) = box17503_9_gram1655_run0 := by decide +kernel

private def box17503_9_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1655_run0.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a891a850a892855183a943954384a1a381))).map Grid.toRows)
private def box17503_9_gram1655_run8 : Option (Grid 11) := box17503_9_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1655_run8_eq : (box17503_9_gram1655_run0.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a891a850a892855183a943954384a1a381)) = box17503_9_gram1655_run8 := by decide +kernel

private def box17503_9_gram1655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1655_run8.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a8))).map Grid.toRows)
private def box17503_9_gram1655_run16 : Option (Grid 11) := box17503_9_gram1655_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1655_run16_eq : (box17503_9_gram1655_run8.bind (run row17503Orientation.signs 8 0x43104098905295814381405195a892a8)) = box17503_9_gram1655_run16 := by decide +kernel

private theorem box17503_9_gram1655_run : box17503_9_gram1653_right.bind (run row17503Orientation.signs 24 0x43104098905295814381405195a892a891a850a892855183a943954384a1a38153814381a0815081a251803182a02130) = box17503_9_gram1655_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x43104098905295814381405195a892a891a850a892855183a943954384a1a38153814381a0815081a251803182a02130 box17503_9_gram1655_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x43104098905295814381405195a892a891a850a892855183a943954384a1a381 box17503_9_gram1655_run8_eq (box17503_9_gram1655_run16_eq))

def box17503_9_gram1655 : Tree 11 := .close 24 0x43104098905295814381405195a892a891a850a892855183a943954384a1a38153814381a0815081a251803182a02130
private theorem box17503_9_gram1655_checked : box17503_9_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1653_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1655_run (by decide +kernel)

def box17503_9_gram1653 : Tree 11 := .split 43 0x3285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a021303285a25182a02130328551a454a1a25182a093a851a4518354a19381a251a94153a851a8a285918484a1a081a380 1 8 (137542440410966) box17503_9_gram1654 box17503_9_gram1655
private theorem box17503_9_gram1653_checked : box17503_9_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1649_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1653_run box17503_9_gram1653_left_eq box17503_9_gram1653_right_eq box17503_9_gram1654_checked box17503_9_gram1655_checked

def box17503_9_gram1649 : Tree 11 := .split 9 0xa25151a454a151a454a151a4918484a1a041 8 10 (-9903862959274) box17503_9_gram1650 box17503_9_gram1653
private theorem box17503_9_gram1649_checked : box17503_9_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1641_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1649_run box17503_9_gram1649_left_eq box17503_9_gram1649_right_eq box17503_9_gram1650_checked box17503_9_gram1653_checked

def box17503_9_gram1641 : Tree 11 := .split 6 0x90419184518384a1a0818031 1 10 (185942216481569) box17503_9_gram1642 box17503_9_gram1649
private theorem box17503_9_gram1641_checked : box17503_9_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1637_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1641_run box17503_9_gram1641_left_eq box17503_9_gram1641_right_eq box17503_9_gram1642_checked box17503_9_gram1649_checked

def box17503_9_gram1637 : Tree 11 := .split 3 0x53a840a184a0 1 8 (125347651575098) box17503_9_gram1638 box17503_9_gram1641
private theorem box17503_9_gram1637_checked : box17503_9_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1615_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1637_run box17503_9_gram1637_left_eq box17503_9_gram1637_right_eq box17503_9_gram1638_checked box17503_9_gram1641_checked

def box17503_9_gram1615 : Tree 11 := .split 1 0xa041 8 10 (-22478031068009) box17503_9_gram1616 box17503_9_gram1637
theorem box17503_9_gram1615_checked : box17503_9_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1585_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1615_run box17503_9_gram1615_left_eq box17503_9_gram1615_right_eq box17503_9_gram1616_checked box17503_9_gram1637_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

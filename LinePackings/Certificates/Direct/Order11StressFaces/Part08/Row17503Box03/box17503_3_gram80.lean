module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram79_left.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_3_gram80_run0 : Option (Grid 11) := box17503_3_gram80_run0Rows.map Grid.ofRows
private theorem box17503_3_gram80_run0_eq : (box17503_3_gram79_left.bind (run row17503Orientation.signs 1 0x4081)) = box17503_3_gram80_run0 := by decide +kernel

private theorem box17503_3_gram80_run : box17503_3_gram79_left.bind (run row17503Orientation.signs 1 0x4081) = box17503_3_gram80_run0 :=
  box17503_3_gram80_run0_eq

private def box17503_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram80_run0 0 0 1 10 (67299320061414) false).map Grid.toRows)
private def box17503_3_gram80_left : Option (Grid 11) := box17503_3_gram80_leftRows.map Grid.ofRows
private theorem box17503_3_gram80_left_eq : splitChild? row17503Orientation.signs box17503_3_gram80_run0 0 0 1 10 (67299320061414) false = box17503_3_gram80_left := by decide +kernel

private def box17503_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram80_run0 0 0 1 10 (67299320061414) true).map Grid.toRows)
private def box17503_3_gram80_right : Option (Grid 11) := box17503_3_gram80_rightRows.map Grid.ofRows
private theorem box17503_3_gram80_right_eq : splitChild? row17503Orientation.signs box17503_3_gram80_run0 0 0 1 10 (67299320061414) true = box17503_3_gram80_right := by decide +kernel

private def box17503_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram80_left.bind (run row17503Orientation.signs 3 0x84a172a1a041))).map Grid.toRows)
private def box17503_3_gram81_run0 : Option (Grid 11) := box17503_3_gram81_run0Rows.map Grid.ofRows
private theorem box17503_3_gram81_run0_eq : (box17503_3_gram80_left.bind (run row17503Orientation.signs 3 0x84a172a1a041)) = box17503_3_gram81_run0 := by decide +kernel

private theorem box17503_3_gram81_run : box17503_3_gram80_left.bind (run row17503Orientation.signs 3 0x84a172a1a041) = box17503_3_gram81_run0 :=
  box17503_3_gram81_run0_eq

private def box17503_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram81_run0 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram81_left : Option (Grid 11) := box17503_3_gram81_leftRows.map Grid.ofRows
private theorem box17503_3_gram81_left_eq : splitChild? row17503Orientation.signs box17503_3_gram81_run0 0 0 8 10 (-170209619367750) false = box17503_3_gram81_left := by decide +kernel

private def box17503_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram81_run0 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram81_right : Option (Grid 11) := box17503_3_gram81_rightRows.map Grid.ofRows
private theorem box17503_3_gram81_right_eq : splitChild? row17503Orientation.signs box17503_3_gram81_run0 0 0 8 10 (-170209619367750) true = box17503_3_gram81_right := by decide +kernel

private theorem box17503_3_gram82_run : box17503_3_gram81_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram81_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram81_left

private def box17503_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram81_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram82_left : Option (Grid 11) := box17503_3_gram82_leftRows.map Grid.ofRows
private theorem box17503_3_gram82_left_eq : splitChild? row17503Orientation.signs box17503_3_gram81_left 0 0 1 8 (121256414159129) false = box17503_3_gram82_left := by decide +kernel

private def box17503_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram81_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram82_right : Option (Grid 11) := box17503_3_gram82_rightRows.map Grid.ofRows
private theorem box17503_3_gram82_right_eq : splitChild? row17503Orientation.signs box17503_3_gram81_left 0 0 1 8 (121256414159129) true = box17503_3_gram82_right := by decide +kernel

private def box17503_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram82_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729692a1a081a0412180918497a184a1a98140818031))).map Grid.toRows)
private def box17503_3_gram83_run0 : Option (Grid 11) := box17503_3_gram83_run0Rows.map Grid.ofRows
private theorem box17503_3_gram83_run0_eq : (box17503_3_gram82_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729692a1a081a0412180918497a184a1a98140818031)) = box17503_3_gram83_run0 := by decide +kernel

private def box17503_3_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram83_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729692a1a081))).map Grid.toRows)
private def box17503_3_gram83_run8 : Option (Grid 11) := box17503_3_gram83_run8Rows.map Grid.ofRows
private theorem box17503_3_gram83_run8_eq : (box17503_3_gram83_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729692a1a081)) = box17503_3_gram83_run8 := by decide +kernel

private theorem box17503_3_gram83_run : box17503_3_gram82_left.bind (run row17503Orientation.signs 14 0xa052a27150a8729692a1a081a0412180918497a184a1a98140818031) = box17503_3_gram83_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa052a27150a8729692a1a081a0412180918497a184a1a98140818031 box17503_3_gram83_run0_eq (box17503_3_gram83_run8_eq)

def box17503_3_gram83 : Tree 11 := .close 14 0xa052a27150a8729692a1a081a0412180918497a184a1a98140818031
private theorem box17503_3_gram83_checked : box17503_3_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram83_run (by decide +kernel)

private def box17503_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram82_right.bind (run row17503Orientation.signs 8 0x905292a190a1927697a1a98090a1a98090a1a98050a8a0414031908393814381918484a1a0818031))).map Grid.toRows)
private def box17503_3_gram84_run0 : Option (Grid 11) := box17503_3_gram84_run0Rows.map Grid.ofRows
private theorem box17503_3_gram84_run0_eq : (box17503_3_gram82_right.bind (run row17503Orientation.signs 8 0x905292a190a1927697a1a98090a1a98090a1a98050a8a0414031908393814381918484a1a0818031)) = box17503_3_gram84_run0 := by decide +kernel

private def box17503_3_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram84_run0.bind (run row17503Orientation.signs 8 0x905292a190a1927697a1a98090a1a98090a1a98050a8a041))).map Grid.toRows)
private def box17503_3_gram84_run8 : Option (Grid 11) := box17503_3_gram84_run8Rows.map Grid.ofRows
private theorem box17503_3_gram84_run8_eq : (box17503_3_gram84_run0.bind (run row17503Orientation.signs 8 0x905292a190a1927697a1a98090a1a98090a1a98050a8a041)) = box17503_3_gram84_run8 := by decide +kernel

private def box17503_3_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram84_run8.bind (run row17503Orientation.signs 4 0x905292a190a19276))).map Grid.toRows)
private def box17503_3_gram84_run16 : Option (Grid 11) := box17503_3_gram84_run16Rows.map Grid.ofRows
private theorem box17503_3_gram84_run16_eq : (box17503_3_gram84_run8.bind (run row17503Orientation.signs 4 0x905292a190a19276)) = box17503_3_gram84_run16 := by decide +kernel

private theorem box17503_3_gram84_run : box17503_3_gram82_right.bind (run row17503Orientation.signs 20 0x905292a190a1927697a1a98090a1a98090a1a98050a8a0414031908393814381918484a1a0818031) = box17503_3_gram84_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a190a1927697a1a98090a1a98090a1a98050a8a0414031908393814381918484a1a0818031 box17503_3_gram84_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a190a1927697a1a98090a1a98090a1a98050a8a041 box17503_3_gram84_run8_eq (box17503_3_gram84_run16_eq))

private def box17503_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram84_run16 0 0 1 10 (54435532648122) false).map Grid.toRows)
private def box17503_3_gram84_left : Option (Grid 11) := box17503_3_gram84_leftRows.map Grid.ofRows
private theorem box17503_3_gram84_left_eq : splitChild? row17503Orientation.signs box17503_3_gram84_run16 0 0 1 10 (54435532648122) false = box17503_3_gram84_left := by decide +kernel

private def box17503_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram84_run16 0 0 1 10 (54435532648122) true).map Grid.toRows)
private def box17503_3_gram84_right : Option (Grid 11) := box17503_3_gram84_rightRows.map Grid.ofRows
private theorem box17503_3_gram84_right_eq : splitChild? row17503Orientation.signs box17503_3_gram84_run16 0 0 1 10 (54435532648122) true = box17503_3_gram84_right := by decide +kernel

private def box17503_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram84_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927697a172a1))).map Grid.toRows)
private def box17503_3_gram85_run0 : Option (Grid 11) := box17503_3_gram85_run0Rows.map Grid.ofRows
private theorem box17503_3_gram85_run0_eq : (box17503_3_gram84_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927697a172a1)) = box17503_3_gram85_run0 := by decide +kernel

private def box17503_3_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram85_run0.bind (run row17503Orientation.signs 3 0x813232818231))).map Grid.toRows)
private def box17503_3_gram85_run8 : Option (Grid 11) := box17503_3_gram85_run8Rows.map Grid.ofRows
private theorem box17503_3_gram85_run8_eq : (box17503_3_gram85_run0.bind (run row17503Orientation.signs 3 0x813232818231)) = box17503_3_gram85_run8 := by decide +kernel

private theorem box17503_3_gram85_run : box17503_3_gram84_left.bind (run row17503Orientation.signs 11 0x813232818231218082302130321021a9927697a172a1) = box17503_3_gram85_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x813232818231218082302130321021a9927697a172a1 box17503_3_gram85_run0_eq (box17503_3_gram85_run8_eq)

def box17503_3_gram85 : Tree 11 := .close 11 0x813232818231218082302130321021a9927697a172a1
private theorem box17503_3_gram85_checked : box17503_3_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram85_run (by decide +kernel)

private def box17503_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram84_right.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a190a1a980918484a172a190a1a081a980))).map Grid.toRows)
private def box17503_3_gram86_run0 : Option (Grid 11) := box17503_3_gram86_run0Rows.map Grid.ofRows
private theorem box17503_3_gram86_run0_eq : (box17503_3_gram84_right.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a190a1a980918484a172a190a1a081a980)) = box17503_3_gram86_run0 := by decide +kernel

private def box17503_3_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram86_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a1))).map Grid.toRows)
private def box17503_3_gram86_run8 : Option (Grid 11) := box17503_3_gram86_run8Rows.map Grid.ofRows
private theorem box17503_3_gram86_run8_eq : (box17503_3_gram86_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a1)) = box17503_3_gram86_run8 := by decide +kernel

private def box17503_3_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram86_run8.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271))).map Grid.toRows)
private def box17503_3_gram86_run16 : Option (Grid 11) := box17503_3_gram86_run16Rows.map Grid.ofRows
private theorem box17503_3_gram86_run16_eq : (box17503_3_gram86_run8.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a271)) = box17503_3_gram86_run16 := by decide +kernel

private def box17503_3_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram86_run16.bind (run row17503Orientation.signs 5 0x81323281823121808230))).map Grid.toRows)
private def box17503_3_gram86_run24 : Option (Grid 11) := box17503_3_gram86_run24Rows.map Grid.ofRows
private theorem box17503_3_gram86_run24_eq : (box17503_3_gram86_run16.bind (run row17503Orientation.signs 5 0x81323281823121808230)) = box17503_3_gram86_run24 := by decide +kernel

private theorem box17503_3_gram86_run : box17503_3_gram84_right.bind (run row17503Orientation.signs 29 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a190a1a980918484a172a190a1a081a980) = box17503_3_gram86_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a190a1a980918484a172a190a1a081a980 box17503_3_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a1 box17503_3_gram86_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x813232818231218082302130321021a9927682a597a172a1a271 box17503_3_gram86_run16_eq (box17503_3_gram86_run24_eq)))

def box17503_3_gram86 : Tree 11 := .close 29 0x813232818231218082302130321021a9927682a597a172a1a271a9802130321021a97296927697a192a190a1a980918484a172a190a1a081a980
private theorem box17503_3_gram86_checked : box17503_3_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram86_run (by decide +kernel)

def box17503_3_gram84 : Tree 11 := .split 20 0x905292a190a1927697a1a98090a1a98090a1a98050a8a0414031908393814381918484a1a0818031 1 10 (54435532648122) box17503_3_gram85 box17503_3_gram86
private theorem box17503_3_gram84_checked : box17503_3_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram82_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram84_run box17503_3_gram84_left_eq box17503_3_gram84_right_eq box17503_3_gram85_checked box17503_3_gram86_checked

def box17503_3_gram82 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram83 box17503_3_gram84
private theorem box17503_3_gram82_checked : box17503_3_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram82_run box17503_3_gram82_left_eq box17503_3_gram82_right_eq box17503_3_gram83_checked box17503_3_gram84_checked

private def box17503_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram81_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_3_gram87_run0 : Option (Grid 11) := box17503_3_gram87_run0Rows.map Grid.ofRows
private theorem box17503_3_gram87_run0_eq : (box17503_3_gram81_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_3_gram87_run0 := by decide +kernel

private theorem box17503_3_gram87_run : box17503_3_gram81_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_3_gram87_run0 :=
  box17503_3_gram87_run0_eq

private def box17503_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram87_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram87_left : Option (Grid 11) := box17503_3_gram87_leftRows.map Grid.ofRows
private theorem box17503_3_gram87_left_eq : splitChild? row17503Orientation.signs box17503_3_gram87_run0 0 0 1 8 (121256414159129) false = box17503_3_gram87_left := by decide +kernel

private def box17503_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram87_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram87_right : Option (Grid 11) := box17503_3_gram87_rightRows.map Grid.ofRows
private theorem box17503_3_gram87_right_eq : splitChild? row17503Orientation.signs box17503_3_gram87_run0 0 0 1 8 (121256414159129) true = box17503_3_gram87_right := by decide +kernel

private def box17503_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram87_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182712180827050a8a087708350a287a1a0818031))).map Grid.toRows)
private def box17503_3_gram88_run0 : Option (Grid 11) := box17503_3_gram88_run0Rows.map Grid.ofRows
private theorem box17503_3_gram88_run0_eq : (box17503_3_gram87_left.bind (run row17503Orientation.signs 8 0x1083805282a1a28182712180827050a8a087708350a287a1a0818031)) = box17503_3_gram88_run0 := by decide +kernel

private def box17503_3_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram88_run0.bind (run row17503Orientation.signs 6 0x1083805282a1a28182712180))).map Grid.toRows)
private def box17503_3_gram88_run8 : Option (Grid 11) := box17503_3_gram88_run8Rows.map Grid.ofRows
private theorem box17503_3_gram88_run8_eq : (box17503_3_gram88_run0.bind (run row17503Orientation.signs 6 0x1083805282a1a28182712180)) = box17503_3_gram88_run8 := by decide +kernel

private theorem box17503_3_gram88_run : box17503_3_gram87_left.bind (run row17503Orientation.signs 14 0x1083805282a1a28182712180827050a8a087708350a287a1a0818031) = box17503_3_gram88_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x1083805282a1a28182712180827050a8a087708350a287a1a0818031 box17503_3_gram88_run0_eq (box17503_3_gram88_run8_eq)

def box17503_3_gram88 : Tree 11 := .close 14 0x1083805282a1a28182712180827050a8a087708350a287a1a0818031
private theorem box17503_3_gram88_checked : box17503_3_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram88_run (by decide +kernel)

private def box17503_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram87_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031))).map Grid.toRows)
private def box17503_3_gram89_run0 : Option (Grid 11) := box17503_3_gram89_run0Rows.map Grid.ofRows
private theorem box17503_3_gram89_run0_eq : (box17503_3_gram87_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031)) = box17503_3_gram89_run0 := by decide +kernel

private theorem box17503_3_gram89_run : box17503_3_gram87_right.bind (run row17503Orientation.signs 8 0x5183a04153a84081a34184a143818031) = box17503_3_gram89_run0 :=
  box17503_3_gram89_run0_eq

private def box17503_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram89_run0 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram89_left : Option (Grid 11) := box17503_3_gram89_leftRows.map Grid.ofRows
private theorem box17503_3_gram89_left_eq : splitChild? row17503Orientation.signs box17503_3_gram89_run0 0 0 8 10 (-157345831954458) false = box17503_3_gram89_left := by decide +kernel

private def box17503_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram89_run0 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram89_right : Option (Grid 11) := box17503_3_gram89_rightRows.map Grid.ofRows
private theorem box17503_3_gram89_right_eq : splitChild? row17503Orientation.signs box17503_3_gram89_run0 0 0 8 10 (-157345831954458) true = box17503_3_gram89_right := by decide +kernel

private def box17503_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram89_left.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052605275a19381a25184a051a850a8a081))).map Grid.toRows)
private def box17503_3_gram90_run0 : Option (Grid 11) := box17503_3_gram90_run0Rows.map Grid.ofRows
private theorem box17503_3_gram90_run0_eq : (box17503_3_gram89_left.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052605275a19381a25184a051a850a8a081)) = box17503_3_gram90_run0 := by decide +kernel

private def box17503_3_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram90_run0.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052))).map Grid.toRows)
private def box17503_3_gram90_run8 : Option (Grid 11) := box17503_3_gram90_run8Rows.map Grid.ofRows
private theorem box17503_3_gram90_run8_eq : (box17503_3_gram90_run0.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052)) = box17503_3_gram90_run8 := by decide +kernel

private def box17503_3_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram90_run8.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9))).map Grid.toRows)
private def box17503_3_gram90_run16 : Option (Grid 11) := box17503_3_gram90_run16Rows.map Grid.ofRows
private theorem box17503_3_gram90_run16_eq : (box17503_3_gram90_run8.bind (run row17503Orientation.signs 8 0xa852a291a2518231a921218082302130321021a9)) = box17503_3_gram90_run16 := by decide +kernel

private def box17503_3_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram90_run16.bind (run row17503Orientation.signs 2 0xa852a291))).map Grid.toRows)
private def box17503_3_gram90_run24 : Option (Grid 11) := box17503_3_gram90_run24Rows.map Grid.ofRows
private theorem box17503_3_gram90_run24_eq : (box17503_3_gram90_run16.bind (run row17503Orientation.signs 2 0xa852a291)) = box17503_3_gram90_run24 := by decide +kernel

private theorem box17503_3_gram90_run : box17503_3_gram89_left.bind (run row17503Orientation.signs 26 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052605275a19381a25184a051a850a8a081) = box17503_3_gram90_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052605275a19381a25184a051a850a8a081 box17503_3_gram90_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052 box17503_3_gram90_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a291a2518231a921218082302130321021a9 box17503_3_gram90_run16_eq (box17503_3_gram90_run24_eq)))

def box17503_3_gram90 : Tree 11 := .close 26 0xa852a291a2518231a921218082302130321021a9927697a17251a980918490839062a052605275a19381a25184a051a850a8a081
private theorem box17503_3_gram90_checked : box17503_3_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram90_run (by decide +kernel)

private def box17503_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram89_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1978182a021a0a980a285a05287a182a1a25151a850a8918487a3a381a081))).map Grid.toRows)
private def box17503_3_gram91_run0 : Option (Grid 11) := box17503_3_gram91_run0Rows.map Grid.ofRows
private theorem box17503_3_gram91_run0_eq : (box17503_3_gram89_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1978182a021a0a980a285a05287a182a1a25151a850a8918487a3a381a081)) = box17503_3_gram91_run0 := by decide +kernel

private def box17503_3_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram91_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1978182a021a0a980a285a05287a1))).map Grid.toRows)
private def box17503_3_gram91_run8 : Option (Grid 11) := box17503_3_gram91_run8Rows.map Grid.ofRows
private theorem box17503_3_gram91_run8_eq : (box17503_3_gram91_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1978182a021a0a980a285a05287a1)) = box17503_3_gram91_run8 := by decide +kernel

private def box17503_3_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram91_run8.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_3_gram91_run16 : Option (Grid 11) := box17503_3_gram91_run16Rows.map Grid.ofRows
private theorem box17503_3_gram91_run16_eq : (box17503_3_gram91_run8.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_3_gram91_run16 := by decide +kernel

private theorem box17503_3_gram91_run : box17503_3_gram89_right.bind (run row17503Orientation.signs 19 0x21a77296a28592a1978182a021a0a980a285a05287a182a1a25151a850a8918487a3a381a081) = box17503_3_gram91_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a1978182a021a0a980a285a05287a182a1a25151a850a8918487a3a381a081 box17503_3_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a1978182a021a0a980a285a05287a1 box17503_3_gram91_run8_eq (box17503_3_gram91_run16_eq))

def box17503_3_gram91 : Tree 11 := .close 19 0x21a77296a28592a1978182a021a0a980a285a05287a182a1a25151a850a8918487a3a381a081
private theorem box17503_3_gram91_checked : box17503_3_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram91_run (by decide +kernel)

def box17503_3_gram89 : Tree 11 := .split 8 0x5183a04153a84081a34184a143818031 8 10 (-157345831954458) box17503_3_gram90 box17503_3_gram91
private theorem box17503_3_gram89_checked : box17503_3_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram89_run box17503_3_gram89_left_eq box17503_3_gram89_right_eq box17503_3_gram90_checked box17503_3_gram91_checked

def box17503_3_gram87 : Tree 11 := .split 1 0x75a8 1 8 (121256414159129) box17503_3_gram88 box17503_3_gram89
private theorem box17503_3_gram87_checked : box17503_3_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram87_run box17503_3_gram87_left_eq box17503_3_gram87_right_eq box17503_3_gram88_checked box17503_3_gram89_checked

def box17503_3_gram81 : Tree 11 := .split 3 0x84a172a1a041 8 10 (-170209619367750) box17503_3_gram82 box17503_3_gram87
private theorem box17503_3_gram81_checked : box17503_3_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram80_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram81_run box17503_3_gram81_left_eq box17503_3_gram81_right_eq box17503_3_gram82_checked box17503_3_gram87_checked

private theorem box17503_3_gram92_run : box17503_3_gram80_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram80_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram80_right

private def box17503_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram80_right 0 0 8 10 (-170209619367750) false).map Grid.toRows)
private def box17503_3_gram92_left : Option (Grid 11) := box17503_3_gram92_leftRows.map Grid.ofRows
private theorem box17503_3_gram92_left_eq : splitChild? row17503Orientation.signs box17503_3_gram80_right 0 0 8 10 (-170209619367750) false = box17503_3_gram92_left := by decide +kernel

private def box17503_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram80_right 0 0 8 10 (-170209619367750) true).map Grid.toRows)
private def box17503_3_gram92_right : Option (Grid 11) := box17503_3_gram92_rightRows.map Grid.ofRows
private theorem box17503_3_gram92_right_eq : splitChild? row17503Orientation.signs box17503_3_gram80_right 0 0 8 10 (-170209619367750) true = box17503_3_gram92_right := by decide +kernel

private def box17503_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram92_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_3_gram93_run0 : Option (Grid 11) := box17503_3_gram93_run0Rows.map Grid.ofRows
private theorem box17503_3_gram93_run0_eq : (box17503_3_gram92_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_3_gram93_run0 := by decide +kernel

private theorem box17503_3_gram93_run : box17503_3_gram92_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_3_gram93_run0 :=
  box17503_3_gram93_run0_eq

private def box17503_3_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram93_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram93_left : Option (Grid 11) := box17503_3_gram93_leftRows.map Grid.ofRows
private theorem box17503_3_gram93_left_eq : splitChild? row17503Orientation.signs box17503_3_gram93_run0 0 0 1 8 (121256414159129) false = box17503_3_gram93_left := by decide +kernel

private def box17503_3_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram93_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram93_right : Option (Grid 11) := box17503_3_gram93_rightRows.map Grid.ofRows
private theorem box17503_3_gram93_right_eq : splitChild? row17503Orientation.signs box17503_3_gram93_run0 0 0 1 8 (121256414159129) true = box17503_3_gram93_right := by decide +kernel

private def box17503_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram93_left.bind (run row17503Orientation.signs 8 0xa852a271823121a77296a28597a192818231321092a12180918484a1a9818031))).map Grid.toRows)
private def box17503_3_gram94_run0 : Option (Grid 11) := box17503_3_gram94_run0Rows.map Grid.ofRows
private theorem box17503_3_gram94_run0_eq : (box17503_3_gram93_left.bind (run row17503Orientation.signs 8 0xa852a271823121a77296a28597a192818231321092a12180918484a1a9818031)) = box17503_3_gram94_run0 := by decide +kernel

private def box17503_3_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram94_run0.bind (run row17503Orientation.signs 8 0xa852a271823121a77296a28597a19281))).map Grid.toRows)
private def box17503_3_gram94_run8 : Option (Grid 11) := box17503_3_gram94_run8Rows.map Grid.ofRows
private theorem box17503_3_gram94_run8_eq : (box17503_3_gram94_run0.bind (run row17503Orientation.signs 8 0xa852a271823121a77296a28597a19281)) = box17503_3_gram94_run8 := by decide +kernel

private theorem box17503_3_gram94_run : box17503_3_gram93_left.bind (run row17503Orientation.signs 16 0xa852a271823121a77296a28597a192818231321092a12180918484a1a9818031) = box17503_3_gram94_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa852a271823121a77296a28597a192818231321092a12180918484a1a9818031 box17503_3_gram94_run0_eq (box17503_3_gram94_run8_eq)

def box17503_3_gram94 : Tree 11 := .close 16 0xa852a271823121a77296a28597a192818231321092a12180918484a1a9818031
private theorem box17503_3_gram94_checked : box17503_3_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram94_run (by decide +kernel)

private def box17503_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram93_right.bind (run row17503Orientation.signs 8 0xa041403190837481938143819184748387a184a14381a0818031))).map Grid.toRows)
private def box17503_3_gram95_run0 : Option (Grid 11) := box17503_3_gram95_run0Rows.map Grid.ofRows
private theorem box17503_3_gram95_run0_eq : (box17503_3_gram93_right.bind (run row17503Orientation.signs 8 0xa041403190837481938143819184748387a184a14381a0818031)) = box17503_3_gram95_run0 := by decide +kernel

private def box17503_3_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram95_run0.bind (run row17503Orientation.signs 5 0xa0414031908374819381))).map Grid.toRows)
private def box17503_3_gram95_run8 : Option (Grid 11) := box17503_3_gram95_run8Rows.map Grid.ofRows
private theorem box17503_3_gram95_run8_eq : (box17503_3_gram95_run0.bind (run row17503Orientation.signs 5 0xa0414031908374819381)) = box17503_3_gram95_run8 := by decide +kernel

private theorem box17503_3_gram95_run : box17503_3_gram93_right.bind (run row17503Orientation.signs 13 0xa041403190837481938143819184748387a184a14381a0818031) = box17503_3_gram95_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa041403190837481938143819184748387a184a14381a0818031 box17503_3_gram95_run0_eq (box17503_3_gram95_run8_eq)

private def box17503_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram95_run8 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram95_left : Option (Grid 11) := box17503_3_gram95_leftRows.map Grid.ofRows
private theorem box17503_3_gram95_left_eq : splitChild? row17503Orientation.signs box17503_3_gram95_run8 0 0 1 10 (80163107474706) false = box17503_3_gram95_left := by decide +kernel

private def box17503_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram95_run8 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram95_right : Option (Grid 11) := box17503_3_gram95_rightRows.map Grid.ofRows
private theorem box17503_3_gram95_right_eq : splitChild? row17503Orientation.signs box17503_3_gram95_run8 0 0 1 10 (80163107474706) true = box17503_3_gram95_right := by decide +kernel

private def box17503_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram95_left.bind (run row17503Orientation.signs 8 0x927697a172a190a1a98064a774a190a1a0414031a980718387a190a1438171a4918484a174a1a981a041))).map Grid.toRows)
private def box17503_3_gram96_run0 : Option (Grid 11) := box17503_3_gram96_run0Rows.map Grid.ofRows
private theorem box17503_3_gram96_run0_eq : (box17503_3_gram95_left.bind (run row17503Orientation.signs 8 0x927697a172a190a1a98064a774a190a1a0414031a980718387a190a1438171a4918484a174a1a981a041)) = box17503_3_gram96_run0 := by decide +kernel

private def box17503_3_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram96_run0.bind (run row17503Orientation.signs 8 0x927697a172a190a1a98064a774a190a1a0414031a980718387a1))).map Grid.toRows)
private def box17503_3_gram96_run8 : Option (Grid 11) := box17503_3_gram96_run8Rows.map Grid.ofRows
private theorem box17503_3_gram96_run8_eq : (box17503_3_gram96_run0.bind (run row17503Orientation.signs 8 0x927697a172a190a1a98064a774a190a1a0414031a980718387a1)) = box17503_3_gram96_run8 := by decide +kernel

private def box17503_3_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram96_run8.bind (run row17503Orientation.signs 5 0x927697a172a190a1a980))).map Grid.toRows)
private def box17503_3_gram96_run16 : Option (Grid 11) := box17503_3_gram96_run16Rows.map Grid.ofRows
private theorem box17503_3_gram96_run16_eq : (box17503_3_gram96_run8.bind (run row17503Orientation.signs 5 0x927697a172a190a1a980)) = box17503_3_gram96_run16 := by decide +kernel

private theorem box17503_3_gram96_run : box17503_3_gram95_left.bind (run row17503Orientation.signs 21 0x927697a172a190a1a98064a774a190a1a0414031a980718387a190a1438171a4918484a174a1a981a041) = box17503_3_gram96_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927697a172a190a1a98064a774a190a1a0414031a980718387a190a1438171a4918484a174a1a981a041 box17503_3_gram96_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a172a190a1a98064a774a190a1a0414031a980718387a1 box17503_3_gram96_run8_eq (box17503_3_gram96_run16_eq))

private def box17503_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram96_run16 0 0 8 10 (-183073406781042) false).map Grid.toRows)
private def box17503_3_gram96_left : Option (Grid 11) := box17503_3_gram96_leftRows.map Grid.ofRows
private theorem box17503_3_gram96_left_eq : splitChild? row17503Orientation.signs box17503_3_gram96_run16 0 0 8 10 (-183073406781042) false = box17503_3_gram96_left := by decide +kernel

private def box17503_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram96_run16 0 0 8 10 (-183073406781042) true).map Grid.toRows)
private def box17503_3_gram96_right : Option (Grid 11) := box17503_3_gram96_rightRows.map Grid.ofRows
private theorem box17503_3_gram96_right_eq : splitChild? row17503Orientation.signs box17503_3_gram96_run16 0 0 8 10 (-183073406781042) true = box17503_3_gram96_right := by decide +kernel

private def box17503_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram96_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a04296718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_3_gram97_run0 : Option (Grid 11) := box17503_3_gram97_run0Rows.map Grid.ofRows
private theorem box17503_3_gram97_run0_eq : (box17503_3_gram96_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a142a021a04296718387a184a192a1a081a980)) = box17503_3_gram97_run0 := by decide +kernel

private def box17503_3_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram97_run0.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a0))).map Grid.toRows)
private def box17503_3_gram97_run8 : Option (Grid 11) := box17503_3_gram97_run8Rows.map Grid.ofRows
private theorem box17503_3_gram97_run8_eq : (box17503_3_gram97_run0.bind (run row17503Orientation.signs 7 0x21a77296a285824397a192a142a0)) = box17503_3_gram97_run8 := by decide +kernel

private theorem box17503_3_gram97_run : box17503_3_gram96_left.bind (run row17503Orientation.signs 15 0x21a77296a285824397a192a142a021a04296718387a184a192a1a081a980) = box17503_3_gram97_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a285824397a192a142a021a04296718387a184a192a1a081a980 box17503_3_gram97_run0_eq (box17503_3_gram97_run8_eq)

def box17503_3_gram97 : Tree 11 := .close 15 0x21a77296a285824397a192a142a021a04296718387a184a192a1a081a980
private theorem box17503_3_gram97_checked : box17503_3_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram96_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram97_run (by decide +kernel)

private def box17503_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram96_right.bind (run row17503Orientation.signs 8 0x729653a842969276a38592a172a142a021a0a285a980))).map Grid.toRows)
private def box17503_3_gram98_run0 : Option (Grid 11) := box17503_3_gram98_run0Rows.map Grid.ofRows
private theorem box17503_3_gram98_run0_eq : (box17503_3_gram96_right.bind (run row17503Orientation.signs 8 0x729653a842969276a38592a172a142a021a0a285a980)) = box17503_3_gram98_run0 := by decide +kernel

private def box17503_3_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram98_run0.bind (run row17503Orientation.signs 3 0x729653a84296))).map Grid.toRows)
private def box17503_3_gram98_run8 : Option (Grid 11) := box17503_3_gram98_run8Rows.map Grid.ofRows
private theorem box17503_3_gram98_run8_eq : (box17503_3_gram98_run0.bind (run row17503Orientation.signs 3 0x729653a84296)) = box17503_3_gram98_run8 := by decide +kernel

private theorem box17503_3_gram98_run : box17503_3_gram96_right.bind (run row17503Orientation.signs 11 0x729653a842969276a38592a172a142a021a0a285a980) = box17503_3_gram98_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x729653a842969276a38592a172a142a021a0a285a980 box17503_3_gram98_run0_eq (box17503_3_gram98_run8_eq)

private def box17503_3_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram98_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram98_left : Option (Grid 11) := box17503_3_gram98_leftRows.map Grid.ofRows
private theorem box17503_3_gram98_left_eq : splitChild? row17503Orientation.signs box17503_3_gram98_run8 0 0 1 8 (133703210831663) false = box17503_3_gram98_left := by decide +kernel

private def box17503_3_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram98_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram98_right : Option (Grid 11) := box17503_3_gram98_rightRows.map Grid.ofRows
private theorem box17503_3_gram98_right_eq : splitChild? row17503Orientation.signs box17503_3_gram98_run8 0 0 1 8 (133703210831663) true = box17503_3_gram98_right := by decide +kernel

private def box17503_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram98_left.bind (run row17503Orientation.signs 8 0x80929082905292a18271a2518731a9802180824051a850a8518387a184a140a1a08190818031))).map Grid.toRows)
private def box17503_3_gram99_run0 : Option (Grid 11) := box17503_3_gram99_run0Rows.map Grid.ofRows
private theorem box17503_3_gram99_run0_eq : (box17503_3_gram98_left.bind (run row17503Orientation.signs 8 0x80929082905292a18271a2518731a9802180824051a850a8518387a184a140a1a08190818031)) = box17503_3_gram99_run0 := by decide +kernel

private def box17503_3_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram99_run0.bind (run row17503Orientation.signs 8 0x80929082905292a18271a2518731a9802180824051a8))).map Grid.toRows)
private def box17503_3_gram99_run8 : Option (Grid 11) := box17503_3_gram99_run8Rows.map Grid.ofRows
private theorem box17503_3_gram99_run8_eq : (box17503_3_gram99_run0.bind (run row17503Orientation.signs 8 0x80929082905292a18271a2518731a9802180824051a8)) = box17503_3_gram99_run8 := by decide +kernel

private def box17503_3_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram99_run8.bind (run row17503Orientation.signs 3 0x809290829052))).map Grid.toRows)
private def box17503_3_gram99_run16 : Option (Grid 11) := box17503_3_gram99_run16Rows.map Grid.ofRows
private theorem box17503_3_gram99_run16_eq : (box17503_3_gram99_run8.bind (run row17503Orientation.signs 3 0x809290829052)) = box17503_3_gram99_run16 := by decide +kernel

private theorem box17503_3_gram99_run : box17503_3_gram98_left.bind (run row17503Orientation.signs 19 0x80929082905292a18271a2518731a9802180824051a850a8518387a184a140a1a08190818031) = box17503_3_gram99_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80929082905292a18271a2518731a9802180824051a850a8518387a184a140a1a08190818031 box17503_3_gram99_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80929082905292a18271a2518731a9802180824051a8 box17503_3_gram99_run8_eq (box17503_3_gram99_run16_eq))

def box17503_3_gram99 : Tree 11 := .close 19 0x80929082905292a18271a2518731a9802180824051a850a8518387a184a140a1a08190818031
private theorem box17503_3_gram99_checked : box17503_3_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram98_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram99_run (by decide +kernel)

private def box17503_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram98_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a98084a14381a081908140818031))).map Grid.toRows)
private def box17503_3_gram100_run0 : Option (Grid 11) := box17503_3_gram100_run0Rows.map Grid.ofRows
private theorem box17503_3_gram100_run0_eq : (box17503_3_gram98_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a021a0a98084a14381a081908140818031)) = box17503_3_gram100_run0 := by decide +kernel

private def box17503_3_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram100_run0.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a0))).map Grid.toRows)
private def box17503_3_gram100_run8 : Option (Grid 11) := box17503_3_gram100_run8Rows.map Grid.ofRows
private theorem box17503_3_gram100_run8_eq : (box17503_3_gram100_run0.bind (run row17503Orientation.signs 6 0x21a77296a285824392a142a0)) = box17503_3_gram100_run8 := by decide +kernel

private theorem box17503_3_gram100_run : box17503_3_gram98_right.bind (run row17503Orientation.signs 14 0x21a77296a285824392a142a021a0a98084a14381a081908140818031) = box17503_3_gram100_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a285824392a142a021a0a98084a14381a081908140818031 box17503_3_gram100_run0_eq (box17503_3_gram100_run8_eq)

def box17503_3_gram100 : Tree 11 := .close 14 0x21a77296a285824392a142a021a0a98084a14381a081908140818031
private theorem box17503_3_gram100_checked : box17503_3_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram98_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram100_run (by decide +kernel)

def box17503_3_gram98 : Tree 11 := .split 11 0x729653a842969276a38592a172a142a021a0a285a980 1 8 (133703210831663) box17503_3_gram99 box17503_3_gram100
private theorem box17503_3_gram98_checked : box17503_3_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram98_run box17503_3_gram98_left_eq box17503_3_gram98_right_eq box17503_3_gram99_checked box17503_3_gram100_checked

def box17503_3_gram96 : Tree 11 := .split 21 0x927697a172a190a1a98064a774a190a1a0414031a980718387a190a1438171a4918484a174a1a981a041 8 10 (-183073406781042) box17503_3_gram97 box17503_3_gram98
private theorem box17503_3_gram96_checked : box17503_3_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram95_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram96_run box17503_3_gram96_left_eq box17503_3_gram96_right_eq box17503_3_gram97_checked box17503_3_gram98_checked

private def box17503_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram95_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a94121a091a891a471a4718387a174a1a081))).map Grid.toRows)
private def box17503_3_gram101_run0 : Option (Grid 11) := box17503_3_gram101_run0Rows.map Grid.ofRows
private theorem box17503_3_gram101_run0_eq : (box17503_3_gram95_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a94121a091a891a471a4718387a174a1a081)) = box17503_3_gram101_run0 := by decide +kernel

private def box17503_3_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a941))).map Grid.toRows)
private def box17503_3_gram101_run8 : Option (Grid 11) := box17503_3_gram101_run8Rows.map Grid.ofRows
private theorem box17503_3_gram101_run8_eq : (box17503_3_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a941)) = box17503_3_gram101_run8 := by decide +kernel

private def box17503_3_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram101_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271))).map Grid.toRows)
private def box17503_3_gram101_run16 : Option (Grid 11) := box17503_3_gram101_run16Rows.map Grid.ofRows
private theorem box17503_3_gram101_run16_eq : (box17503_3_gram101_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271)) = box17503_3_gram101_run16 := by decide +kernel

private theorem box17503_3_gram101_run : box17503_3_gram95_right.bind (run row17503Orientation.signs 24 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a94121a091a891a471a4718387a174a1a081) = box17503_3_gram101_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a94121a091a891a471a4718387a174a1a081 box17503_3_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a941 box17503_3_gram101_run8_eq (box17503_3_gram101_run16_eq))

def box17503_3_gram101 : Tree 11 := .close 24 0x21a77296a28592a18231218082a5a27132107296718397a187a192a172a1a94121a091a891a471a4718387a174a1a081
private theorem box17503_3_gram101_checked : box17503_3_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram95_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram101_run (by decide +kernel)

def box17503_3_gram95 : Tree 11 := .split 13 0xa041403190837481938143819184748387a184a14381a0818031 1 10 (80163107474706) box17503_3_gram96 box17503_3_gram101
private theorem box17503_3_gram95_checked : box17503_3_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram93_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram95_run box17503_3_gram95_left_eq box17503_3_gram95_right_eq box17503_3_gram96_checked box17503_3_gram101_checked

def box17503_3_gram93 : Tree 11 := .split 1 0x84a1 1 8 (121256414159129) box17503_3_gram94 box17503_3_gram95
private theorem box17503_3_gram93_checked : box17503_3_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram92_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram93_run box17503_3_gram93_left_eq box17503_3_gram93_right_eq box17503_3_gram94_checked box17503_3_gram95_checked

private def box17503_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram92_right.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_3_gram102_run0 : Option (Grid 11) := box17503_3_gram102_run0Rows.map Grid.ofRows
private theorem box17503_3_gram102_run0_eq : (box17503_3_gram92_right.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_3_gram102_run0 := by decide +kernel

private theorem box17503_3_gram102_run : box17503_3_gram92_right.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_3_gram102_run0 :=
  box17503_3_gram102_run0_eq

private def box17503_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram102_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram102_left : Option (Grid 11) := box17503_3_gram102_leftRows.map Grid.ofRows
private theorem box17503_3_gram102_left_eq : splitChild? row17503Orientation.signs box17503_3_gram102_run0 0 0 1 8 (121256414159129) false = box17503_3_gram102_left := by decide +kernel

private def box17503_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram102_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram102_right : Option (Grid 11) := box17503_3_gram102_rightRows.map Grid.ofRows
private theorem box17503_3_gram102_right_eq : splitChild? row17503Orientation.signs box17503_3_gram102_run0 0 0 1 8 (121256414159129) true = box17503_3_gram102_right := by decide +kernel

private def box17503_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram102_left.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a1823184a0a9803210a081a041218040818031))).map Grid.toRows)
private def box17503_3_gram103_run0 : Option (Grid 11) := box17503_3_gram103_run0Rows.map Grid.ofRows
private theorem box17503_3_gram103_run0_eq : (box17503_3_gram102_left.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a1823184a0a9803210a081a041218040818031)) = box17503_3_gram103_run0 := by decide +kernel

private def box17503_3_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram103_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a18231))).map Grid.toRows)
private def box17503_3_gram103_run8 : Option (Grid 11) := box17503_3_gram103_run8Rows.map Grid.ofRows
private theorem box17503_3_gram103_run8_eq : (box17503_3_gram103_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a18231)) = box17503_3_gram103_run8 := by decide +kernel

private def box17503_3_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram103_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a1))).map Grid.toRows)
private def box17503_3_gram103_run16 : Option (Grid 11) := box17503_3_gram103_run16Rows.map Grid.ofRows
private theorem box17503_3_gram103_run16_eq : (box17503_3_gram103_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a2859182976292a172a1)) = box17503_3_gram103_run16 := by decide +kernel

private def box17503_3_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram103_run16.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_3_gram103_run24 : Option (Grid 11) := box17503_3_gram103_run24Rows.map Grid.ofRows
private theorem box17503_3_gram103_run24_eq : (box17503_3_gram103_run16.bind (run row17503Orientation.signs 1 0x2198)) = box17503_3_gram103_run24 := by decide +kernel

private theorem box17503_3_gram103_run : box17503_3_gram102_left.bind (run row17503Orientation.signs 25 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a1823184a0a9803210a081a041218040818031) = box17503_3_gram103_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a1823184a0a9803210a081a041218040818031 box17503_3_gram103_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a18231 box17503_3_gram103_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a772969276a2859182976292a172a1 box17503_3_gram103_run16_eq (box17503_3_gram103_run24_eq)))

def box17503_3_gram103 : Tree 11 := .close 25 0x219821a772969276a2859182976292a172a182a0a280218082a5a285918482a1823184a0a9803210a081a041218040818031
private theorem box17503_3_gram103_checked : box17503_3_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram102_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram103_run (by decide +kernel)

private def box17503_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram102_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram104_run0 : Option (Grid 11) := box17503_3_gram104_run0Rows.map Grid.ofRows
private theorem box17503_3_gram104_run0_eq : (box17503_3_gram102_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram104_run0 := by decide +kernel

private theorem box17503_3_gram104_run : box17503_3_gram102_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram104_run0 :=
  box17503_3_gram104_run0_eq

private def box17503_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram104_run0 0 0 1 10 (80163107474706) false).map Grid.toRows)
private def box17503_3_gram104_left : Option (Grid 11) := box17503_3_gram104_leftRows.map Grid.ofRows
private theorem box17503_3_gram104_left_eq : splitChild? row17503Orientation.signs box17503_3_gram104_run0 0 0 1 10 (80163107474706) false = box17503_3_gram104_left := by decide +kernel

private def box17503_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram104_run0 0 0 1 10 (80163107474706) true).map Grid.toRows)
private def box17503_3_gram104_right : Option (Grid 11) := box17503_3_gram104_rightRows.map Grid.ofRows
private theorem box17503_3_gram104_right_eq : splitChild? row17503Orientation.signs box17503_3_gram104_run0 0 0 1 10 (80163107474706) true = box17503_3_gram104_right := by decide +kernel

private def box17503_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram104_left.bind (run row17503Orientation.signs 8 0x745375a154a1518353a8a381a341a041908393814381408151a8918484a1a371))).map Grid.toRows)
private def box17503_3_gram105_run0 : Option (Grid 11) := box17503_3_gram105_run0Rows.map Grid.ofRows
private theorem box17503_3_gram105_run0_eq : (box17503_3_gram104_left.bind (run row17503Orientation.signs 8 0x745375a154a1518353a8a381a341a041908393814381408151a8918484a1a371)) = box17503_3_gram105_run0 := by decide +kernel

private def box17503_3_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram105_run0.bind (run row17503Orientation.signs 8 0x745375a154a1518353a8a381a341a041))).map Grid.toRows)
private def box17503_3_gram105_run8 : Option (Grid 11) := box17503_3_gram105_run8Rows.map Grid.ofRows
private theorem box17503_3_gram105_run8_eq : (box17503_3_gram105_run0.bind (run row17503Orientation.signs 8 0x745375a154a1518353a8a381a341a041)) = box17503_3_gram105_run8 := by decide +kernel

private theorem box17503_3_gram105_run : box17503_3_gram104_left.bind (run row17503Orientation.signs 16 0x745375a154a1518353a8a381a341a041908393814381408151a8918484a1a371) = box17503_3_gram105_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x745375a154a1518353a8a381a341a041908393814381408151a8918484a1a371 box17503_3_gram105_run0_eq (box17503_3_gram105_run8_eq)

private def box17503_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram105_run8 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram105_left : Option (Grid 11) := box17503_3_gram105_leftRows.map Grid.ofRows
private theorem box17503_3_gram105_left_eq : splitChild? row17503Orientation.signs box17503_3_gram105_run8 0 0 8 10 (-157345831954458) false = box17503_3_gram105_left := by decide +kernel

private def box17503_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram105_run8 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram105_right : Option (Grid 11) := box17503_3_gram105_rightRows.map Grid.ofRows
private theorem box17503_3_gram105_right_eq : splitChild? row17503Orientation.signs box17503_3_gram105_run8 0 0 8 10 (-157345831954458) true = box17503_3_gram105_right := by decide +kernel

private def box17503_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram105_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980512051a850a8918487a184a140a1a081))).map Grid.toRows)
private def box17503_3_gram106_run0 : Option (Grid 11) := box17503_3_gram106_run0Rows.map Grid.ofRows
private theorem box17503_3_gram106_run0_eq : (box17503_3_gram105_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980512051a850a8918487a184a140a1a081)) = box17503_3_gram106_run0 := by decide +kernel

private def box17503_3_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram106_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980))).map Grid.toRows)
private def box17503_3_gram106_run8 : Option (Grid 11) := box17503_3_gram106_run8Rows.map Grid.ofRows
private theorem box17503_3_gram106_run8_eq : (box17503_3_gram106_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980)) = box17503_3_gram106_run8 := by decide +kernel

private def box17503_3_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram106_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062))).map Grid.toRows)
private def box17503_3_gram106_run16 : Option (Grid 11) := box17503_3_gram106_run16Rows.map Grid.ofRows
private theorem box17503_3_gram106_run16_eq : (box17503_3_gram106_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062)) = box17503_3_gram106_run16 := by decide +kernel

private def box17503_3_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram106_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1))).map Grid.toRows)
private def box17503_3_gram106_run24 : Option (Grid 11) := box17503_3_gram106_run24Rows.map Grid.ofRows
private theorem box17503_3_gram106_run24_eq : (box17503_3_gram106_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1)) = box17503_3_gram106_run24 := by decide +kernel

private def box17503_3_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram106_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a98021808240213051203210))).map Grid.toRows)
private def box17503_3_gram106_run32 : Option (Grid 11) := box17503_3_gram106_run32Rows.map Grid.ofRows
private theorem box17503_3_gram106_run32_eq : (box17503_3_gram106_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a98021808240213051203210)) = box17503_3_gram106_run32 := by decide +kernel

private def box17503_3_gram106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram106_run32.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_3_gram106_run40 : Option (Grid 11) := box17503_3_gram106_run40Rows.map Grid.ofRows
private theorem box17503_3_gram106_run40_eq : (box17503_3_gram106_run32.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_3_gram106_run40 := by decide +kernel

private theorem box17503_3_gram106_run : box17503_3_gram105_left.bind (run row17503Orientation.signs 41 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980512051a850a8918487a184a140a1a081) = box17503_3_gram106_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980512051a850a8918487a184a140a1a081 box17503_3_gram106_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980 box17503_3_gram106_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062 box17503_3_gram106_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1 box17503_3_gram106_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a291a251a98021808240213051203210 box17503_3_gram106_run32_eq (box17503_3_gram106_run40_eq)))))

def box17503_3_gram106 : Tree 11 := .close 41 0x92a1a291a251a9802180824021305120321021a94296927682a5906297a192a190a1a2517251a980648051a864a771a49062605275a174a190a1748142a021a0a980512051a850a8918487a184a140a1a081
private theorem box17503_3_gram106_checked : box17503_3_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram105_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram106_run (by decide +kernel)

private def box17503_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram105_right.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052a251215051a850a89384918484a1a081))).map Grid.toRows)
private def box17503_3_gram107_run0 : Option (Grid 11) := box17503_3_gram107_run0Rows.map Grid.ofRows
private theorem box17503_3_gram107_run0_eq : (box17503_3_gram105_right.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052a251215051a850a89384918484a1a081)) = box17503_3_gram107_run0 := by decide +kernel

private def box17503_3_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram107_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052))).map Grid.toRows)
private def box17503_3_gram107_run8 : Option (Grid 11) := box17503_3_gram107_run8Rows.map Grid.ofRows
private theorem box17503_3_gram107_run8_eq : (box17503_3_gram107_run0.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052)) = box17503_3_gram107_run8 := by decide +kernel

private def box17503_3_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram107_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a1))).map Grid.toRows)
private def box17503_3_gram107_run16 : Option (Grid 11) := box17503_3_gram107_run16Rows.map Grid.ofRows
private theorem box17503_3_gram107_run16_eq : (box17503_3_gram107_run8.bind (run row17503Orientation.signs 8 0x219821a77296927672a5a28597a175a1)) = box17503_3_gram107_run16 := by decide +kernel

private theorem box17503_3_gram107_run : box17503_3_gram105_right.bind (run row17503Orientation.signs 24 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052a251215051a850a89384918484a1a081) = box17503_3_gram107_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052a251215051a850a89384918484a1a081 box17503_3_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052 box17503_3_gram107_run8_eq (box17503_3_gram107_run16_eq))

def box17503_3_gram107 : Tree 11 := .close 24 0x219821a77296927672a5a28597a175a192a1a25182a021a0a980908390626052a251215051a850a89384918484a1a081
private theorem box17503_3_gram107_checked : box17503_3_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram105_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram107_run (by decide +kernel)

def box17503_3_gram105 : Tree 11 := .split 16 0x745375a154a1518353a8a381a341a041908393814381408151a8918484a1a371 8 10 (-157345831954458) box17503_3_gram106 box17503_3_gram107
private theorem box17503_3_gram105_checked : box17503_3_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram104_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram105_run box17503_3_gram105_left_eq box17503_3_gram105_right_eq box17503_3_gram106_checked box17503_3_gram107_checked

private def box17503_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram104_right.bind (run row17503Orientation.signs 8 0xa38575a1438175a851a851a487a184a1a371))).map Grid.toRows)
private def box17503_3_gram108_run0 : Option (Grid 11) := box17503_3_gram108_run0Rows.map Grid.ofRows
private theorem box17503_3_gram108_run0_eq : (box17503_3_gram104_right.bind (run row17503Orientation.signs 8 0xa38575a1438175a851a851a487a184a1a371)) = box17503_3_gram108_run0 := by decide +kernel

private def box17503_3_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram108_run0.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_3_gram108_run8 : Option (Grid 11) := box17503_3_gram108_run8Rows.map Grid.ofRows
private theorem box17503_3_gram108_run8_eq : (box17503_3_gram108_run0.bind (run row17503Orientation.signs 1 0xa385)) = box17503_3_gram108_run8 := by decide +kernel

private theorem box17503_3_gram108_run : box17503_3_gram104_right.bind (run row17503Orientation.signs 9 0xa38575a1438175a851a851a487a184a1a371) = box17503_3_gram108_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa38575a1438175a851a851a487a184a1a371 box17503_3_gram108_run0_eq (box17503_3_gram108_run8_eq)

private def box17503_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram108_run8 0 0 8 10 (-157345831954458) false).map Grid.toRows)
private def box17503_3_gram108_left : Option (Grid 11) := box17503_3_gram108_leftRows.map Grid.ofRows
private theorem box17503_3_gram108_left_eq : splitChild? row17503Orientation.signs box17503_3_gram108_run8 0 0 8 10 (-157345831954458) false = box17503_3_gram108_left := by decide +kernel

private def box17503_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram108_run8 0 0 8 10 (-157345831954458) true).map Grid.toRows)
private def box17503_3_gram108_right : Option (Grid 11) := box17503_3_gram108_rightRows.map Grid.ofRows
private theorem box17503_3_gram108_right_eq : splitChild? row17503Orientation.signs box17503_3_gram108_run8 0 0 8 10 (-157345831954458) true = box17503_3_gram108_right := by decide +kernel

private def box17503_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram108_left.bind (run row17503Orientation.signs 8 0xa385a041403153a871a4908374a174819381a3859184748387a184a1))).map Grid.toRows)
private def box17503_3_gram109_run0 : Option (Grid 11) := box17503_3_gram109_run0Rows.map Grid.ofRows
private theorem box17503_3_gram109_run0_eq : (box17503_3_gram108_left.bind (run row17503Orientation.signs 8 0xa385a041403153a871a4908374a174819381a3859184748387a184a1)) = box17503_3_gram109_run0 := by decide +kernel

private def box17503_3_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram109_run0.bind (run row17503Orientation.signs 6 0xa385a041403153a871a49083))).map Grid.toRows)
private def box17503_3_gram109_run8 : Option (Grid 11) := box17503_3_gram109_run8Rows.map Grid.ofRows
private theorem box17503_3_gram109_run8_eq : (box17503_3_gram109_run0.bind (run row17503Orientation.signs 6 0xa385a041403153a871a49083)) = box17503_3_gram109_run8 := by decide +kernel

private theorem box17503_3_gram109_run : box17503_3_gram108_left.bind (run row17503Orientation.signs 14 0xa385a041403153a871a4908374a174819381a3859184748387a184a1) = box17503_3_gram109_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa385a041403153a871a4908374a174819381a3859184748387a184a1 box17503_3_gram109_run0_eq (box17503_3_gram109_run8_eq)

private def box17503_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram109_run8 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram109_left : Option (Grid 11) := box17503_3_gram109_leftRows.map Grid.ofRows
private theorem box17503_3_gram109_left_eq : splitChild? row17503Orientation.signs box17503_3_gram109_run8 0 0 1 8 (133703210831663) false = box17503_3_gram109_left := by decide +kernel

private def box17503_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram109_run8 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram109_right : Option (Grid 11) := box17503_3_gram109_rightRows.map Grid.ofRows
private theorem box17503_3_gram109_right_eq : splitChild? row17503Orientation.signs box17503_3_gram109_run8 0 0 1 8 (133703210831663) true = box17503_3_gram109_right := by decide +kernel

private def box17503_3_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram109_left.bind (run row17503Orientation.signs 8 0x927692a172a19781a2518731a980218051a85187918487a184a190a1a981a0818031))).map Grid.toRows)
private def box17503_3_gram110_run0 : Option (Grid 11) := box17503_3_gram110_run0Rows.map Grid.ofRows
private theorem box17503_3_gram110_run0_eq : (box17503_3_gram109_left.bind (run row17503Orientation.signs 8 0x927692a172a19781a2518731a980218051a85187918487a184a190a1a981a0818031)) = box17503_3_gram110_run0 := by decide +kernel

private def box17503_3_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram110_run0.bind (run row17503Orientation.signs 8 0x927692a172a19781a2518731a980218051a8))).map Grid.toRows)
private def box17503_3_gram110_run8 : Option (Grid 11) := box17503_3_gram110_run8Rows.map Grid.ofRows
private theorem box17503_3_gram110_run8_eq : (box17503_3_gram110_run0.bind (run row17503Orientation.signs 8 0x927692a172a19781a2518731a980218051a8)) = box17503_3_gram110_run8 := by decide +kernel

private def box17503_3_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram110_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_3_gram110_run16 : Option (Grid 11) := box17503_3_gram110_run16Rows.map Grid.ofRows
private theorem box17503_3_gram110_run16_eq : (box17503_3_gram110_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_3_gram110_run16 := by decide +kernel

private theorem box17503_3_gram110_run : box17503_3_gram109_left.bind (run row17503Orientation.signs 17 0x927692a172a19781a2518731a980218051a85187918487a184a190a1a981a0818031) = box17503_3_gram110_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a172a19781a2518731a980218051a85187918487a184a190a1a981a0818031 box17503_3_gram110_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a172a19781a2518731a980218051a8 box17503_3_gram110_run8_eq (box17503_3_gram110_run16_eq))

def box17503_3_gram110 : Tree 11 := .close 17 0x927692a172a19781a2518731a980218051a85187918487a184a190a1a981a0818031
private theorem box17503_3_gram110_checked : box17503_3_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram109_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram110_run (by decide +kernel)

private def box17503_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram109_right.bind (run row17503Orientation.signs 8 0xa852a2718271a251873121805187729687a397a192a1a371a94121a091a851a87183a08387a1a381a0818031))).map Grid.toRows)
private def box17503_3_gram111_run0 : Option (Grid 11) := box17503_3_gram111_run0Rows.map Grid.ofRows
private theorem box17503_3_gram111_run0_eq : (box17503_3_gram109_right.bind (run row17503Orientation.signs 8 0xa852a2718271a251873121805187729687a397a192a1a371a94121a091a851a87183a08387a1a381a0818031)) = box17503_3_gram111_run0 := by decide +kernel

private def box17503_3_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram111_run0.bind (run row17503Orientation.signs 8 0xa852a2718271a251873121805187729687a397a192a1a371a94121a0))).map Grid.toRows)
private def box17503_3_gram111_run8 : Option (Grid 11) := box17503_3_gram111_run8Rows.map Grid.ofRows
private theorem box17503_3_gram111_run8_eq : (box17503_3_gram111_run0.bind (run row17503Orientation.signs 8 0xa852a2718271a251873121805187729687a397a192a1a371a94121a0)) = box17503_3_gram111_run8 := by decide +kernel

private def box17503_3_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram111_run8.bind (run row17503Orientation.signs 6 0xa852a2718271a25187312180))).map Grid.toRows)
private def box17503_3_gram111_run16 : Option (Grid 11) := box17503_3_gram111_run16Rows.map Grid.ofRows
private theorem box17503_3_gram111_run16_eq : (box17503_3_gram111_run8.bind (run row17503Orientation.signs 6 0xa852a2718271a25187312180)) = box17503_3_gram111_run16 := by decide +kernel

private theorem box17503_3_gram111_run : box17503_3_gram109_right.bind (run row17503Orientation.signs 22 0xa852a2718271a251873121805187729687a397a192a1a371a94121a091a851a87183a08387a1a381a0818031) = box17503_3_gram111_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a2718271a251873121805187729687a397a192a1a371a94121a091a851a87183a08387a1a381a0818031 box17503_3_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a2718271a251873121805187729687a397a192a1a371a94121a0 box17503_3_gram111_run8_eq (box17503_3_gram111_run16_eq))

def box17503_3_gram111 : Tree 11 := .close 22 0xa852a2718271a251873121805187729687a397a192a1a371a94121a091a851a87183a08387a1a381a0818031
private theorem box17503_3_gram111_checked : box17503_3_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram109_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram111_run (by decide +kernel)

def box17503_3_gram109 : Tree 11 := .split 14 0xa385a041403153a871a4908374a174819381a3859184748387a184a1 1 8 (133703210831663) box17503_3_gram110 box17503_3_gram111
private theorem box17503_3_gram109_checked : box17503_3_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram108_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram109_run box17503_3_gram109_left_eq box17503_3_gram109_right_eq box17503_3_gram110_checked box17503_3_gram111_checked

private def box17503_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram108_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a19381a081a03153a851a8918484a1a381))).map Grid.toRows)
private def box17503_3_gram112_run0 : Option (Grid 11) := box17503_3_gram112_run0Rows.map Grid.ofRows
private theorem box17503_3_gram112_run0_eq : (box17503_3_gram108_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a19381a081a03153a851a8918484a1a381)) = box17503_3_gram112_run0 := by decide +kernel

private def box17503_3_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram112_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a1))).map Grid.toRows)
private def box17503_3_gram112_run8 : Option (Grid 11) := box17503_3_gram112_run8Rows.map Grid.ofRows
private theorem box17503_3_gram112_run8_eq : (box17503_3_gram112_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a1)) = box17503_3_gram112_run8 := by decide +kernel

private def box17503_3_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram112_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a1))).map Grid.toRows)
private def box17503_3_gram112_run16 : Option (Grid 11) := box17503_3_gram112_run16Rows.map Grid.ofRows
private theorem box17503_3_gram112_run16_eq : (box17503_3_gram112_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a1)) = box17503_3_gram112_run16 := by decide +kernel

private def box17503_3_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram112_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a1))).map Grid.toRows)
private def box17503_3_gram112_run24 : Option (Grid 11) := box17503_3_gram112_run24Rows.map Grid.ofRows
private theorem box17503_3_gram112_run24_eq : (box17503_3_gram112_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a1)) = box17503_3_gram112_run24 := by decide +kernel

private def box17503_3_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram112_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a0))).map Grid.toRows)
private def box17503_3_gram112_run32 : Option (Grid 11) := box17503_3_gram112_run32Rows.map Grid.ofRows
private theorem box17503_3_gram112_run32_eq : (box17503_3_gram112_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a285a974976292a1a251725182a0)) = box17503_3_gram112_run32 := by decide +kernel

private def box17503_3_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram112_run32.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_3_gram112_run40 : Option (Grid 11) := box17503_3_gram112_run40Rows.map Grid.ofRows
private theorem box17503_3_gram112_run40_eq : (box17503_3_gram112_run32.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_3_gram112_run40 := by decide +kernel

private theorem box17503_3_gram112_run : box17503_3_gram108_right.bind (run row17503Orientation.signs 44 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a19381a081a03153a851a8918484a1a381) = box17503_3_gram112_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a19381a081a03153a851a8918484a1a381 box17503_3_gram112_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a1 box17503_3_gram112_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a1 box17503_3_gram112_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a1 box17503_3_gram112_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927682a5a285a974976292a1a251725182a0 box17503_3_gram112_run32_eq (box17503_3_gram112_run40_eq)))))

def box17503_3_gram112 : Tree 11 := .close 44 0x321021a932a8927682a5a285a974976292a1a251725182a021802130321032a8927682a597a475a174a1a371a251725121a071a475a174a17481a251a98051a851839083745354a19381a081a03153a851a8918484a1a381
private theorem box17503_3_gram112_checked : box17503_3_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram108_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram112_run (by decide +kernel)

def box17503_3_gram108 : Tree 11 := .split 9 0xa38575a1438175a851a851a487a184a1a371 8 10 (-157345831954458) box17503_3_gram109 box17503_3_gram112
private theorem box17503_3_gram108_checked : box17503_3_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram104_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram108_run box17503_3_gram108_left_eq box17503_3_gram108_right_eq box17503_3_gram109_checked box17503_3_gram112_checked

def box17503_3_gram104 : Tree 11 := .split 1 0x8031 1 10 (80163107474706) box17503_3_gram105 box17503_3_gram108
private theorem box17503_3_gram104_checked : box17503_3_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram102_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram104_run box17503_3_gram104_left_eq box17503_3_gram104_right_eq box17503_3_gram105_checked box17503_3_gram108_checked

def box17503_3_gram102 : Tree 11 := .split 2 0x75a8a285 1 8 (121256414159129) box17503_3_gram103 box17503_3_gram104
private theorem box17503_3_gram102_checked : box17503_3_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram92_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram102_run box17503_3_gram102_left_eq box17503_3_gram102_right_eq box17503_3_gram103_checked box17503_3_gram104_checked

def box17503_3_gram92 : Tree 11 := .split 0 0x0 8 10 (-170209619367750) box17503_3_gram93 box17503_3_gram102
private theorem box17503_3_gram92_checked : box17503_3_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram80_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram92_run box17503_3_gram92_left_eq box17503_3_gram92_right_eq box17503_3_gram93_checked box17503_3_gram102_checked

def box17503_3_gram80 : Tree 11 := .split 1 0x4081 1 10 (67299320061414) box17503_3_gram81 box17503_3_gram92
theorem box17503_3_gram80_checked : box17503_3_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram80_run box17503_3_gram80_left_eq box17503_3_gram80_right_eq box17503_3_gram81_checked box17503_3_gram92_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

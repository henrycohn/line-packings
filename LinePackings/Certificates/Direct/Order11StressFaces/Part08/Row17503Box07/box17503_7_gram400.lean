module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram399_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_7_gram400_run0 : Option (Grid 11) := box17503_7_gram400_run0Rows.map Grid.ofRows
private theorem box17503_7_gram400_run0_eq : (box17503_7_gram399_left.bind (run row17503Orientation.signs 8 0x82a5a28582a5a28582a5a28582a5a28582a5)) = box17503_7_gram400_run0 := by decide +kernel

private def box17503_7_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram400_run0.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_7_gram400_run8 : Option (Grid 11) := box17503_7_gram400_run8Rows.map Grid.ofRows
private theorem box17503_7_gram400_run8_eq : (box17503_7_gram400_run0.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_7_gram400_run8 := by decide +kernel

private theorem box17503_7_gram400_run : box17503_7_gram399_left.bind (run row17503Orientation.signs 9 0x82a5a28582a5a28582a5a28582a5a28582a5) = box17503_7_gram400_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a5a28582a5a28582a5a28582a5a28582a5 box17503_7_gram400_run0_eq (box17503_7_gram400_run8_eq)

private def box17503_7_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram400_run8 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram400_left : Option (Grid 11) := box17503_7_gram400_leftRows.map Grid.ofRows
private theorem box17503_7_gram400_left_eq : splitChild? row17503Orientation.signs box17503_7_gram400_run8 0 0 1 8 (50300022876450) false = box17503_7_gram400_left := by decide +kernel

private def box17503_7_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram400_run8 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram400_right : Option (Grid 11) := box17503_7_gram400_rightRows.map Grid.ofRows
private theorem box17503_7_gram400_right_eq : splitChild? row17503Orientation.signs box17503_7_gram400_run8 0 0 1 8 (50300022876450) true = box17503_7_gram400_right := by decide +kernel

private def box17503_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram400_left.bind (run row17503Orientation.signs 6 0x867161206183438187312180))).map Grid.toRows)
private def box17503_7_gram401_run0 : Option (Grid 11) := box17503_7_gram401_run0Rows.map Grid.ofRows
private theorem box17503_7_gram401_run0_eq : (box17503_7_gram400_left.bind (run row17503Orientation.signs 6 0x867161206183438187312180)) = box17503_7_gram401_run0 := by decide +kernel

private theorem box17503_7_gram401_run : box17503_7_gram400_left.bind (run row17503Orientation.signs 6 0x867161206183438187312180) = box17503_7_gram401_run0 :=
  box17503_7_gram401_run0_eq

private def box17503_7_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram401_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram401_left : Option (Grid 11) := box17503_7_gram401_leftRows.map Grid.ofRows
private theorem box17503_7_gram401_left_eq : splitChild? row17503Orientation.signs box17503_7_gram401_run0 0 0 1 10 (121628468289456) false = box17503_7_gram401_left := by decide +kernel

private def box17503_7_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram401_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram401_right : Option (Grid 11) := box17503_7_gram401_rightRows.map Grid.ofRows
private theorem box17503_7_gram401_right_eq : splitChild? row17503Orientation.signs box17503_7_gram401_run0 0 0 1 10 (121628468289456) true = box17503_7_gram401_right := by decide +kernel

private def box17503_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram401_left.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a04160844281408184a042a1a0414210408184a1))).map Grid.toRows)
private def box17503_7_gram402_run0 : Option (Grid 11) := box17503_7_gram402_run0Rows.map Grid.ofRows
private theorem box17503_7_gram402_run0_eq : (box17503_7_gram401_left.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a04160844281408184a042a1a0414210408184a1)) = box17503_7_gram402_run0 := by decide +kernel

private def box17503_7_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_run0.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a0416084))).map Grid.toRows)
private def box17503_7_gram402_run8 : Option (Grid 11) := box17503_7_gram402_run8Rows.map Grid.ofRows
private theorem box17503_7_gram402_run8_eq : (box17503_7_gram402_run0.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a0416084)) = box17503_7_gram402_run8 := by decide +kernel

private def box17503_7_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_run8.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a980))).map Grid.toRows)
private def box17503_7_gram402_run16 : Option (Grid 11) := box17503_7_gram402_run16Rows.map Grid.ofRows
private theorem box17503_7_gram402_run16_eq : (box17503_7_gram402_run8.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a980)) = box17503_7_gram402_run16 := by decide +kernel

private def box17503_7_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_run16.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a0))).map Grid.toRows)
private def box17503_7_gram402_run24 : Option (Grid 11) := box17503_7_gram402_run24Rows.map Grid.ofRows
private theorem box17503_7_gram402_run24_eq : (box17503_7_gram402_run16.bind (run row17503Orientation.signs 8 0x92a460844081a04184a0a980428090624081a04184a0)) = box17503_7_gram402_run24 := by decide +kernel

private def box17503_7_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_run24.bind (run row17503Orientation.signs 3 0x92a460844081))).map Grid.toRows)
private def box17503_7_gram402_run32 : Option (Grid 11) := box17503_7_gram402_run32Rows.map Grid.ofRows
private theorem box17503_7_gram402_run32_eq : (box17503_7_gram402_run24.bind (run row17503Orientation.signs 3 0x92a460844081)) = box17503_7_gram402_run32 := by decide +kernel

private theorem box17503_7_gram402_run : box17503_7_gram401_left.bind (run row17503Orientation.signs 35 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a04160844281408184a042a1a0414210408184a1) = box17503_7_gram402_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a04160844281408184a042a1a0414210408184a1 box17503_7_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a0416084 box17503_7_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a980 box17503_7_gram402_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x92a460844081a04184a0a980428090624081a04184a0 box17503_7_gram402_run24_eq (box17503_7_gram402_run32_eq))))

private def box17503_7_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram402_run32 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram402_left : Option (Grid 11) := box17503_7_gram402_leftRows.map Grid.ofRows
private theorem box17503_7_gram402_left_eq : splitChild? row17503Orientation.signs box17503_7_gram402_run32 0 0 8 10 (-172313925735363) false = box17503_7_gram402_left := by decide +kernel

private def box17503_7_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram402_run32 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram402_right : Option (Grid 11) := box17503_7_gram402_rightRows.map Grid.ofRows
private theorem box17503_7_gram402_right_eq : splitChild? row17503Orientation.signs box17503_7_gram402_run32 0 0 8 10 (-172313925735363) true = box17503_7_gram402_right := by decide +kernel

private def box17503_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_left.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420431092a4608490624281408184a0a980))).map Grid.toRows)
private def box17503_7_gram403_run0 : Option (Grid 11) := box17503_7_gram403_run0Rows.map Grid.ofRows
private theorem box17503_7_gram403_run0_eq : (box17503_7_gram402_left.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420431092a4608490624281408184a0a980)) = box17503_7_gram403_run0 := by decide +kernel

private def box17503_7_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram403_run0.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420))).map Grid.toRows)
private def box17503_7_gram403_run8 : Option (Grid 11) := box17503_7_gram403_run8Rows.map Grid.ofRows
private theorem box17503_7_gram403_run8_eq : (box17503_7_gram403_run0.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420)) = box17503_7_gram403_run8 := by decide +kernel

private def box17503_7_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram403_run8.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062))).map Grid.toRows)
private def box17503_7_gram403_run16 : Option (Grid 11) := box17503_7_gram403_run16Rows.map Grid.ofRows
private theorem box17503_7_gram403_run16_eq : (box17503_7_gram403_run8.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062)) = box17503_7_gram403_run16 := by decide +kernel

private def box17503_7_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram403_run16.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a980))).map Grid.toRows)
private def box17503_7_gram403_run24 : Option (Grid 11) := box17503_7_gram403_run24Rows.map Grid.ofRows
private theorem box17503_7_gram403_run24_eq : (box17503_7_gram403_run16.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a980)) = box17503_7_gram403_run24 := by decide +kernel

private def box17503_7_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram403_run24.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420))).map Grid.toRows)
private def box17503_7_gram403_run32 : Option (Grid 11) := box17503_7_gram403_run32Rows.map Grid.ofRows
private theorem box17503_7_gram403_run32_eq : (box17503_7_gram403_run24.bind (run row17503Orientation.signs 8 0x4276648272a1a28186714280218082406420)) = box17503_7_gram403_run32 := by decide +kernel

private def box17503_7_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram403_run32.bind (run row17503Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17503_7_gram403_run40 : Option (Grid 11) := box17503_7_gram403_run40Rows.map Grid.ofRows
private theorem box17503_7_gram403_run40_eq : (box17503_7_gram403_run32.bind (run row17503Orientation.signs 1 0x4276)) = box17503_7_gram403_run40 := by decide +kernel

private theorem box17503_7_gram403_run : box17503_7_gram402_left.bind (run row17503Orientation.signs 41 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420431092a4608490624281408184a0a980) = box17503_7_gram403_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420431092a4608490624281408184a0a980 box17503_7_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420 box17503_7_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062 box17503_7_gram403_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a980 box17503_7_gram403_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4276648272a1a28186714280218082406420 box17503_7_gram403_run32_eq (box17503_7_gram403_run40_eq)))))

def box17503_7_gram403 : Tree 11 := .close 41 0x4276648272a1a28186714280218082406420429682a592a461949184408184a0a9804280a2406420429692a4608474839062a0814081a041904184a0a98042806420431092a4608490624281408184a0a980
private theorem box17503_7_gram403_checked : box17503_7_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram403_run (by decide +kernel)

private def box17503_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram402_right.bind (run row17503Orientation.signs 8 0x87a18731a8212180812021a882a5a28582a1))).map Grid.toRows)
private def box17503_7_gram404_run0 : Option (Grid 11) := box17503_7_gram404_run0Rows.map Grid.ofRows
private theorem box17503_7_gram404_run0_eq : (box17503_7_gram402_right.bind (run row17503Orientation.signs 8 0x87a18731a8212180812021a882a5a28582a1)) = box17503_7_gram404_run0 := by decide +kernel

private def box17503_7_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram404_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_7_gram404_run8 : Option (Grid 11) := box17503_7_gram404_run8Rows.map Grid.ofRows
private theorem box17503_7_gram404_run8_eq : (box17503_7_gram404_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_7_gram404_run8 := by decide +kernel

private theorem box17503_7_gram404_run : box17503_7_gram402_right.bind (run row17503Orientation.signs 9 0x87a18731a8212180812021a882a5a28582a1) = box17503_7_gram404_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a18731a8212180812021a882a5a28582a1 box17503_7_gram404_run0_eq (box17503_7_gram404_run8_eq)

def box17503_7_gram404 : Tree 11 := .close 9 0x87a18731a8212180812021a882a5a28582a1
private theorem box17503_7_gram404_checked : box17503_7_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram404_run (by decide +kernel)

def box17503_7_gram402 : Tree 11 := .split 35 0x92a460844081a04184a0a980428090624081a04184a092a44081a04184a04081a04184a0a9804081a041904184a0408184a0a04160844281408184a042a1a0414210408184a1 8 10 (-172313925735363) box17503_7_gram403 box17503_7_gram404
private theorem box17503_7_gram402_checked : box17503_7_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram401_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram402_run box17503_7_gram402_left_eq box17503_7_gram402_right_eq box17503_7_gram403_checked box17503_7_gram404_checked

private def box17503_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram401_right.bind (run row17503Orientation.signs 8 0xa980a04190414081867191a461a484a1))).map Grid.toRows)
private def box17503_7_gram405_run0 : Option (Grid 11) := box17503_7_gram405_run0Rows.map Grid.ofRows
private theorem box17503_7_gram405_run0_eq : (box17503_7_gram401_right.bind (run row17503Orientation.signs 8 0xa980a04190414081867191a461a484a1)) = box17503_7_gram405_run0 := by decide +kernel

private theorem box17503_7_gram405_run : box17503_7_gram401_right.bind (run row17503Orientation.signs 8 0xa980a04190414081867191a461a484a1) = box17503_7_gram405_run0 :=
  box17503_7_gram405_run0_eq

private def box17503_7_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram405_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram405_left : Option (Grid 11) := box17503_7_gram405_leftRows.map Grid.ofRows
private theorem box17503_7_gram405_left_eq : splitChild? row17503Orientation.signs box17503_7_gram405_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram405_left := by decide +kernel

private def box17503_7_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram405_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram405_right : Option (Grid 11) := box17503_7_gram405_rightRows.map Grid.ofRows
private theorem box17503_7_gram405_right_eq : splitChild? row17503Orientation.signs box17503_7_gram405_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram405_right := by decide +kernel

private def box17503_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram405_left.bind (run row17503Orientation.signs 8 0x4296648292818240429692a4648042806420408184a0428042814081a04184a04210408184a0))).map Grid.toRows)
private def box17503_7_gram406_run0 : Option (Grid 11) := box17503_7_gram406_run0Rows.map Grid.ofRows
private theorem box17503_7_gram406_run0_eq : (box17503_7_gram405_left.bind (run row17503Orientation.signs 8 0x4296648292818240429692a4648042806420408184a0428042814081a04184a04210408184a0)) = box17503_7_gram406_run0 := by decide +kernel

private def box17503_7_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram406_run0.bind (run row17503Orientation.signs 8 0x4296648292818240429692a4648042806420408184a0))).map Grid.toRows)
private def box17503_7_gram406_run8 : Option (Grid 11) := box17503_7_gram406_run8Rows.map Grid.ofRows
private theorem box17503_7_gram406_run8_eq : (box17503_7_gram406_run0.bind (run row17503Orientation.signs 8 0x4296648292818240429692a4648042806420408184a0)) = box17503_7_gram406_run8 := by decide +kernel

private def box17503_7_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram406_run8.bind (run row17503Orientation.signs 3 0x429664829281))).map Grid.toRows)
private def box17503_7_gram406_run16 : Option (Grid 11) := box17503_7_gram406_run16Rows.map Grid.ofRows
private theorem box17503_7_gram406_run16_eq : (box17503_7_gram406_run8.bind (run row17503Orientation.signs 3 0x429664829281)) = box17503_7_gram406_run16 := by decide +kernel

private theorem box17503_7_gram406_run : box17503_7_gram405_left.bind (run row17503Orientation.signs 19 0x4296648292818240429692a4648042806420408184a0428042814081a04184a04210408184a0) = box17503_7_gram406_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4296648292818240429692a4648042806420408184a0428042814081a04184a04210408184a0 box17503_7_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4296648292818240429692a4648042806420408184a0 box17503_7_gram406_run8_eq (box17503_7_gram406_run16_eq))

def box17503_7_gram406 : Tree 11 := .close 19 0x4296648292818240429692a4648042806420408184a0428042814081a04184a04210408184a0
private theorem box17503_7_gram406_checked : box17503_7_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram405_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram406_run (by decide +kernel)

private def box17503_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram405_right.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_7_gram407_run0 : Option (Grid 11) := box17503_7_gram407_run0Rows.map Grid.ofRows
private theorem box17503_7_gram407_run0_eq : (box17503_7_gram405_right.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_7_gram407_run0 := by decide +kernel

private theorem box17503_7_gram407_run : box17503_7_gram405_right.bind (run row17503Orientation.signs 1 0x92a1) = box17503_7_gram407_run0 :=
  box17503_7_gram407_run0_eq

private def box17503_7_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram407_run0 0 0 1 8 (25740584279472) false).map Grid.toRows)
private def box17503_7_gram407_left : Option (Grid 11) := box17503_7_gram407_leftRows.map Grid.ofRows
private theorem box17503_7_gram407_left_eq : splitChild? row17503Orientation.signs box17503_7_gram407_run0 0 0 1 8 (25740584279472) false = box17503_7_gram407_left := by decide +kernel

private def box17503_7_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram407_run0 0 0 1 8 (25740584279472) true).map Grid.toRows)
private def box17503_7_gram407_right : Option (Grid 11) := box17503_7_gram407_rightRows.map Grid.ofRows
private theorem box17503_7_gram407_right_eq : splitChild? row17503Orientation.signs box17503_7_gram407_run0 0 0 1 8 (25740584279472) true = box17503_7_gram407_right := by decide +kernel

private def box17503_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram407_left.bind (run row17503Orientation.signs 8 0x8042428140818041842184a042a02180421021a882a5a28582a1a0818041))).map Grid.toRows)
private def box17503_7_gram408_run0 : Option (Grid 11) := box17503_7_gram408_run0Rows.map Grid.ofRows
private theorem box17503_7_gram408_run0_eq : (box17503_7_gram407_left.bind (run row17503Orientation.signs 8 0x8042428140818041842184a042a02180421021a882a5a28582a1a0818041)) = box17503_7_gram408_run0 := by decide +kernel

private def box17503_7_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram408_run0.bind (run row17503Orientation.signs 7 0x8042428140818041842184a042a0))).map Grid.toRows)
private def box17503_7_gram408_run8 : Option (Grid 11) := box17503_7_gram408_run8Rows.map Grid.ofRows
private theorem box17503_7_gram408_run8_eq : (box17503_7_gram408_run0.bind (run row17503Orientation.signs 7 0x8042428140818041842184a042a0)) = box17503_7_gram408_run8 := by decide +kernel

private theorem box17503_7_gram408_run : box17503_7_gram407_left.bind (run row17503Orientation.signs 15 0x8042428140818041842184a042a02180421021a882a5a28582a1a0818041) = box17503_7_gram408_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8042428140818041842184a042a02180421021a882a5a28582a1a0818041 box17503_7_gram408_run0_eq (box17503_7_gram408_run8_eq)

def box17503_7_gram408 : Tree 11 := .close 15 0x8042428140818041842184a042a02180421021a882a5a28582a1a0818041
private theorem box17503_7_gram408_checked : box17503_7_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram407_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram408_run (by decide +kernel)

private def box17503_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram407_right.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a042a0218050a86084a081908140818031))).map Grid.toRows)
private def box17503_7_gram409_run0 : Option (Grid 11) := box17503_7_gram409_run0Rows.map Grid.ofRows
private theorem box17503_7_gram409_run0_eq : (box17503_7_gram407_right.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a042a0218050a86084a081908140818031)) = box17503_7_gram409_run0 := by decide +kernel

private def box17503_7_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram409_run0.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a0))).map Grid.toRows)
private def box17503_7_gram409_run8 : Option (Grid 11) := box17503_7_gram409_run8Rows.map Grid.ofRows
private theorem box17503_7_gram409_run8_eq : (box17503_7_gram409_run0.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a0)) = box17503_7_gram409_run8 := by decide +kernel

private def box17503_7_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram409_run8.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084))).map Grid.toRows)
private def box17503_7_gram409_run16 : Option (Grid 11) := box17503_7_gram409_run16Rows.map Grid.ofRows
private theorem box17503_7_gram409_run16_eq : (box17503_7_gram409_run8.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084)) = box17503_7_gram409_run16 := by decide +kernel

private def box17503_7_gram409_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram409_run16.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a280428091806420))).map Grid.toRows)
private def box17503_7_gram409_run24 : Option (Grid 11) := box17503_7_gram409_run24Rows.map Grid.ofRows
private theorem box17503_7_gram409_run24_eq : (box17503_7_gram409_run16.bind (run row17503Orientation.signs 8 0x846286918291867192a082a042a08490a280428091806420)) = box17503_7_gram409_run24 := by decide +kernel

private def box17503_7_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram409_run24.bind (run row17503Orientation.signs 4 0x8462869182918671))).map Grid.toRows)
private def box17503_7_gram409_run32 : Option (Grid 11) := box17503_7_gram409_run32Rows.map Grid.ofRows
private theorem box17503_7_gram409_run32_eq : (box17503_7_gram409_run24.bind (run row17503Orientation.signs 4 0x8462869182918671)) = box17503_7_gram409_run32 := by decide +kernel

private theorem box17503_7_gram409_run : box17503_7_gram407_right.bind (run row17503Orientation.signs 36 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a042a0218050a86084a081908140818031) = box17503_7_gram409_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a042a0218050a86084a081908140818031 box17503_7_gram409_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a0 box17503_7_gram409_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084 box17503_7_gram409_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x846286918291867192a082a042a08490a280428091806420 box17503_7_gram409_run24_eq (box17503_7_gram409_run32_eq))))

def box17503_7_gram409 : Tree 11 := .close 36 0x846286918291867192a082a042a08490a2804280918064206120821021a882a5a285619491849084608482549062605292814281408184a042a0218050a86084a081908140818031
private theorem box17503_7_gram409_checked : box17503_7_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram407_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram409_run (by decide +kernel)

def box17503_7_gram407 : Tree 11 := .split 1 0x92a1 1 8 (25740584279472) box17503_7_gram408 box17503_7_gram409
private theorem box17503_7_gram407_checked : box17503_7_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram405_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram407_run box17503_7_gram407_left_eq box17503_7_gram407_right_eq box17503_7_gram408_checked box17503_7_gram409_checked

def box17503_7_gram405 : Tree 11 := .split 8 0xa980a04190414081867191a461a484a1 8 10 (-172313925735363) box17503_7_gram406 box17503_7_gram407
private theorem box17503_7_gram405_checked : box17503_7_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram401_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram405_run box17503_7_gram405_left_eq box17503_7_gram405_right_eq box17503_7_gram406_checked box17503_7_gram407_checked

def box17503_7_gram401 : Tree 11 := .split 6 0x867161206183438187312180 1 10 (121628468289456) box17503_7_gram402 box17503_7_gram405
private theorem box17503_7_gram401_checked : box17503_7_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram400_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram401_run box17503_7_gram401_left_eq box17503_7_gram401_right_eq box17503_7_gram402_checked box17503_7_gram405_checked

private def box17503_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram400_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_7_gram410_run0 : Option (Grid 11) := box17503_7_gram410_run0Rows.map Grid.ofRows
private theorem box17503_7_gram410_run0_eq : (box17503_7_gram400_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_7_gram410_run0 := by decide +kernel

private theorem box17503_7_gram410_run : box17503_7_gram400_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_7_gram410_run0 :=
  box17503_7_gram410_run0_eq

private def box17503_7_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram410_run0 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram410_left : Option (Grid 11) := box17503_7_gram410_leftRows.map Grid.ofRows
private theorem box17503_7_gram410_left_eq : splitChild? row17503Orientation.signs box17503_7_gram410_run0 0 0 1 10 (121628468289456) false = box17503_7_gram410_left := by decide +kernel

private def box17503_7_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram410_run0 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram410_right : Option (Grid 11) := box17503_7_gram410_rightRows.map Grid.ofRows
private theorem box17503_7_gram410_right_eq : splitChild? row17503Orientation.signs box17503_7_gram410_run0 0 0 1 10 (121628468289456) true = box17503_7_gram410_right := by decide +kernel

private def box17503_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram410_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1))).map Grid.toRows)
private def box17503_7_gram411_run0 : Option (Grid 11) := box17503_7_gram411_run0Rows.map Grid.ofRows
private theorem box17503_7_gram411_run0_eq : (box17503_7_gram410_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1)) = box17503_7_gram411_run0 := by decide +kernel

private theorem box17503_7_gram411_run : box17503_7_gram410_left.bind (run row17503Orientation.signs 5 0x42a1a0414210408184a1) = box17503_7_gram411_run0 :=
  box17503_7_gram411_run0_eq

private def box17503_7_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram411_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram411_left : Option (Grid 11) := box17503_7_gram411_leftRows.map Grid.ofRows
private theorem box17503_7_gram411_left_eq : splitChild? row17503Orientation.signs box17503_7_gram411_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram411_left := by decide +kernel

private def box17503_7_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram411_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram411_right : Option (Grid 11) := box17503_7_gram411_rightRows.map Grid.ofRows
private theorem box17503_7_gram411_right_eq : splitChild? row17503Orientation.signs box17503_7_gram411_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram411_right := by decide +kernel

private def box17503_7_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram411_left.bind (run row17503Orientation.signs 6 0x84a04280a0419041408184a0))).map Grid.toRows)
private def box17503_7_gram412_run0 : Option (Grid 11) := box17503_7_gram412_run0Rows.map Grid.ofRows
private theorem box17503_7_gram412_run0_eq : (box17503_7_gram411_left.bind (run row17503Orientation.signs 6 0x84a04280a0419041408184a0)) = box17503_7_gram412_run0 := by decide +kernel

private theorem box17503_7_gram412_run : box17503_7_gram411_left.bind (run row17503Orientation.signs 6 0x84a04280a0419041408184a0) = box17503_7_gram412_run0 :=
  box17503_7_gram412_run0_eq

private def box17503_7_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram412_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram412_left : Option (Grid 11) := box17503_7_gram412_leftRows.map Grid.ofRows
private theorem box17503_7_gram412_left_eq : splitChild? row17503Orientation.signs box17503_7_gram412_run0 0 0 1 8 (74859461473427) false = box17503_7_gram412_left := by decide +kernel

private def box17503_7_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram412_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram412_right : Option (Grid 11) := box17503_7_gram412_rightRows.map Grid.ofRows
private theorem box17503_7_gram412_right_eq : splitChild? row17503Orientation.signs box17503_7_gram412_run0 0 0 1 8 (74859461473427) true = box17503_7_gram412_right := by decide +kernel

private def box17503_7_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram412_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0a9804280642074a17481a08140818031))).map Grid.toRows)
private def box17503_7_gram413_run0 : Option (Grid 11) := box17503_7_gram413_run0Rows.map Grid.ofRows
private theorem box17503_7_gram413_run0_eq : (box17503_7_gram412_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0a9804280642074a17481a08140818031)) = box17503_7_gram413_run0 := by decide +kernel

private def box17503_7_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram413_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0))).map Grid.toRows)
private def box17503_7_gram413_run8 : Option (Grid 11) := box17503_7_gram413_run8Rows.map Grid.ofRows
private theorem box17503_7_gram413_run8_eq : (box17503_7_gram413_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0)) = box17503_7_gram413_run8 := by decide +kernel

private def box17503_7_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram413_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a1728121808240))).map Grid.toRows)
private def box17503_7_gram413_run16 : Option (Grid 11) := box17503_7_gram413_run16Rows.map Grid.ofRows
private theorem box17503_7_gram413_run16_eq : (box17503_7_gram413_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a28582a1728121808240)) = box17503_7_gram413_run16 := by decide +kernel

private theorem box17503_7_gram413_run : box17503_7_gram412_left.bind (run row17503Orientation.signs 24 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0a9804280642074a17481a08140818031) = box17503_7_gram413_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0a9804280642074a17481a08140818031 box17503_7_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0 box17503_7_gram413_run8_eq (box17503_7_gram413_run16_eq))

def box17503_7_gram413 : Tree 11 := .close 24 0x8420427682a5a28582a172812180824064207296429682a5a28592a4825484a0a9804280642074a17481a08140818031
private theorem box17503_7_gram413_checked : box17503_7_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram412_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram413_run (by decide +kernel)

private def box17503_7_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram412_right.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a882a5a285908474a17481408182318031))).map Grid.toRows)
private def box17503_7_gram414_run0 : Option (Grid 11) := box17503_7_gram414_run0Rows.map Grid.ofRows
private theorem box17503_7_gram414_run0_eq : (box17503_7_gram412_right.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a882a5a285908474a17481408182318031)) = box17503_7_gram414_run0 := by decide +kernel

private def box17503_7_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram414_run0.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a8))).map Grid.toRows)
private def box17503_7_gram414_run8 : Option (Grid 11) := box17503_7_gram414_run8Rows.map Grid.ofRows
private theorem box17503_7_gram414_run8_eq : (box17503_7_gram414_run0.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a8)) = box17503_7_gram414_run8 := by decide +kernel

private def box17503_7_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram414_run8.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180))).map Grid.toRows)
private def box17503_7_gram414_run16 : Option (Grid 11) := box17503_7_gram414_run16Rows.map Grid.ofRows
private theorem box17503_7_gram414_run16_eq : (box17503_7_gram414_run8.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180)) = box17503_7_gram414_run16 := by decide +kernel

private def box17503_7_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram414_run16.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210))).map Grid.toRows)
private def box17503_7_gram414_run24 : Option (Grid 11) := box17503_7_gram414_run24Rows.map Grid.ofRows
private theorem box17503_7_gram414_run24_eq : (box17503_7_gram414_run16.bind (run row17503Orientation.signs 8 0x8642428082408420427682a5a285869292a172a18231218064203210)) = box17503_7_gram414_run24 := by decide +kernel

private def box17503_7_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram414_run24.bind (run row17503Orientation.signs 6 0x8642428082408420427682a5))).map Grid.toRows)
private def box17503_7_gram414_run32 : Option (Grid 11) := box17503_7_gram414_run32Rows.map Grid.ofRows
private theorem box17503_7_gram414_run32_eq : (box17503_7_gram414_run24.bind (run row17503Orientation.signs 6 0x8642428082408420427682a5)) = box17503_7_gram414_run32 := by decide +kernel

private theorem box17503_7_gram414_run : box17503_7_gram412_right.bind (run row17503Orientation.signs 38 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a882a5a285908474a17481408182318031) = box17503_7_gram414_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a882a5a285908474a17481408182318031 box17503_7_gram414_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a8 box17503_7_gram414_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180 box17503_7_gram414_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8642428082408420427682a5a285869292a172a18231218064203210 box17503_7_gram414_run24_eq (box17503_7_gram414_run32_eq))))

def box17503_7_gram414 : Tree 11 := .close 38 0x8642428082408420427682a5a285869292a172a18231218064203210729682a5a28591a292a1823142802180321082a5a285823184a0a980218091a882a5a285908474a17481408182318031
private theorem box17503_7_gram414_checked : box17503_7_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram412_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram414_run (by decide +kernel)

def box17503_7_gram412 : Tree 11 := .split 6 0x84a04280a0419041408184a0 1 8 (74859461473427) box17503_7_gram413 box17503_7_gram414
private theorem box17503_7_gram412_checked : box17503_7_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram411_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram412_run box17503_7_gram412_left_eq box17503_7_gram412_right_eq box17503_7_gram413_checked box17503_7_gram414_checked

private theorem box17503_7_gram415_run : box17503_7_gram411_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram411_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram411_right

private def box17503_7_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram411_right 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram415_left : Option (Grid 11) := box17503_7_gram415_leftRows.map Grid.ofRows
private theorem box17503_7_gram415_left_eq : splitChild? row17503Orientation.signs box17503_7_gram411_right 0 0 1 8 (74859461473427) false = box17503_7_gram415_left := by decide +kernel

private def box17503_7_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram411_right 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram415_right : Option (Grid 11) := box17503_7_gram415_rightRows.map Grid.ofRows
private theorem box17503_7_gram415_right_eq : splitChild? row17503Orientation.signs box17503_7_gram411_right 0 0 1 8 (74859461473427) true = box17503_7_gram415_right := by decide +kernel

private def box17503_7_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram415_left.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a042a04280218050a884a1a08140818031))).map Grid.toRows)
private def box17503_7_gram416_run0 : Option (Grid 11) := box17503_7_gram416_run0Rows.map Grid.ofRows
private theorem box17503_7_gram416_run0_eq : (box17503_7_gram415_left.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a042a04280218050a884a1a08140818031)) = box17503_7_gram416_run0 := by decide +kernel

private def box17503_7_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram416_run0.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a0))).map Grid.toRows)
private def box17503_7_gram416_run8 : Option (Grid 11) := box17503_7_gram416_run8Rows.map Grid.ofRows
private theorem box17503_7_gram416_run8_eq : (box17503_7_gram416_run0.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a0)) = box17503_7_gram416_run8 := by decide +kernel

private def box17503_7_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram416_run8.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120))).map Grid.toRows)
private def box17503_7_gram416_run16 : Option (Grid 11) := box17503_7_gram416_run16Rows.map Grid.ofRows
private theorem box17503_7_gram416_run16_eq : (box17503_7_gram416_run8.bind (run row17503Orientation.signs 8 0x217661949184918282a172a1a28184a021808240823064206120)) = box17503_7_gram416_run16 := by decide +kernel

private def box17503_7_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram416_run16.bind (run row17503Orientation.signs 5 0x217661949184918282a1))).map Grid.toRows)
private def box17503_7_gram416_run24 : Option (Grid 11) := box17503_7_gram416_run24Rows.map Grid.ofRows
private theorem box17503_7_gram416_run24_eq : (box17503_7_gram416_run16.bind (run row17503Orientation.signs 5 0x217661949184918282a1)) = box17503_7_gram416_run24 := by decide +kernel

private theorem box17503_7_gram416_run : box17503_7_gram415_left.bind (run row17503Orientation.signs 29 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a042a04280218050a884a1a08140818031) = box17503_7_gram416_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a042a04280218050a884a1a08140818031 box17503_7_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a0 box17503_7_gram416_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x217661949184918282a172a1a28184a021808240823064206120 box17503_7_gram416_run16_eq (box17503_7_gram416_run24_eq)))

def box17503_7_gram416 : Tree 11 := .close 29 0x217661949184918282a172a1a28184a021808240823064206120321021a882a5a28582546052408184a042a04280218050a884a1a08140818031
private theorem box17503_7_gram416_checked : box17503_7_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram415_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram416_run (by decide +kernel)

private def box17503_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram415_right.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a980218050a882a5a285a0814081904182318031))).map Grid.toRows)
private def box17503_7_gram417_run0 : Option (Grid 11) := box17503_7_gram417_run0Rows.map Grid.ofRows
private theorem box17503_7_gram417_run0_eq : (box17503_7_gram415_right.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a980218050a882a5a285a0814081904182318031)) = box17503_7_gram417_run0 := by decide +kernel

private def box17503_7_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram417_run0.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a9802180))).map Grid.toRows)
private def box17503_7_gram417_run8 : Option (Grid 11) := box17503_7_gram417_run8Rows.map Grid.ofRows
private theorem box17503_7_gram417_run8_eq : (box17503_7_gram417_run0.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a9802180)) = box17503_7_gram417_run8 := by decide +kernel

private def box17503_7_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram417_run8.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285))).map Grid.toRows)
private def box17503_7_gram417_run16 : Option (Grid 11) := box17503_7_gram417_run16Rows.map Grid.ofRows
private theorem box17503_7_gram417_run16_eq : (box17503_7_gram417_run8.bind (run row17503Orientation.signs 8 0x8062605282a5a28560848692508292a182a0a980218082a5a285)) = box17503_7_gram417_run16 := by decide +kernel

private def box17503_7_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram417_run16.bind (run row17503Orientation.signs 5 0x8062605282a5a2856084))).map Grid.toRows)
private def box17503_7_gram417_run24 : Option (Grid 11) := box17503_7_gram417_run24Rows.map Grid.ofRows
private theorem box17503_7_gram417_run24_eq : (box17503_7_gram417_run16.bind (run row17503Orientation.signs 5 0x8062605282a5a2856084)) = box17503_7_gram417_run24 := by decide +kernel

private theorem box17503_7_gram417_run : box17503_7_gram415_right.bind (run row17503Orientation.signs 29 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a980218050a882a5a285a0814081904182318031) = box17503_7_gram417_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a980218050a882a5a285a0814081904182318031 box17503_7_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a9802180 box17503_7_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8062605282a5a28560848692508292a182a0a980218082a5a285 box17503_7_gram417_run16_eq (box17503_7_gram417_run24_eq)))

def box17503_7_gram417 : Tree 11 := .close 29 0x8062605282a5a28560848692508292a182a0a980218082a5a285908491a282a1a28184a082a0a980218050a882a5a285a0814081904182318031
private theorem box17503_7_gram417_checked : box17503_7_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram417_run (by decide +kernel)

def box17503_7_gram415 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram416 box17503_7_gram417
private theorem box17503_7_gram415_checked : box17503_7_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram411_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram415_run box17503_7_gram415_left_eq box17503_7_gram415_right_eq box17503_7_gram416_checked box17503_7_gram417_checked

def box17503_7_gram411 : Tree 11 := .split 5 0x42a1a0414210408184a1 8 10 (-172313925735363) box17503_7_gram412 box17503_7_gram415
private theorem box17503_7_gram411_checked : box17503_7_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram410_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram411_run box17503_7_gram411_left_eq box17503_7_gram411_right_eq box17503_7_gram412_checked box17503_7_gram415_checked

private def box17503_7_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram410_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1))).map Grid.toRows)
private def box17503_7_gram418_run0 : Option (Grid 11) := box17503_7_gram418_run0Rows.map Grid.ofRows
private theorem box17503_7_gram418_run0_eq : (box17503_7_gram410_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1)) = box17503_7_gram418_run0 := by decide +kernel

private theorem box17503_7_gram418_run : box17503_7_gram410_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1) = box17503_7_gram418_run0 :=
  box17503_7_gram418_run0_eq

private def box17503_7_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram418_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram418_left : Option (Grid 11) := box17503_7_gram418_leftRows.map Grid.ofRows
private theorem box17503_7_gram418_left_eq : splitChild? row17503Orientation.signs box17503_7_gram418_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram418_left := by decide +kernel

private def box17503_7_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram418_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram418_right : Option (Grid 11) := box17503_7_gram418_rightRows.map Grid.ofRows
private theorem box17503_7_gram418_right_eq : splitChild? row17503Orientation.signs box17503_7_gram418_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram418_right := by decide +kernel

private def box17503_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram418_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0))).map Grid.toRows)
private def box17503_7_gram419_run0 : Option (Grid 11) := box17503_7_gram419_run0Rows.map Grid.ofRows
private theorem box17503_7_gram419_run0_eq : (box17503_7_gram418_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0)) = box17503_7_gram419_run0 := by decide +kernel

private theorem box17503_7_gram419_run : box17503_7_gram418_left.bind (run row17503Orientation.signs 6 0x84a0a041904191a8408184a0) = box17503_7_gram419_run0 :=
  box17503_7_gram419_run0_eq

private def box17503_7_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram419_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram419_left : Option (Grid 11) := box17503_7_gram419_leftRows.map Grid.ofRows
private theorem box17503_7_gram419_left_eq : splitChild? row17503Orientation.signs box17503_7_gram419_run0 0 0 1 8 (74859461473427) false = box17503_7_gram419_left := by decide +kernel

private def box17503_7_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram419_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram419_right : Option (Grid 11) := box17503_7_gram419_rightRows.map Grid.ofRows
private theorem box17503_7_gram419_right_eq : splitChild? row17503Orientation.signs box17503_7_gram419_run0 0 0 1 8 (74859461473427) true = box17503_7_gram419_right := by decide +kernel

private def box17503_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram419_left.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a9804280642084a14281a081908140818031))).map Grid.toRows)
private def box17503_7_gram420_run0 : Option (Grid 11) := box17503_7_gram420_run0Rows.map Grid.ofRows
private theorem box17503_7_gram420_run0_eq : (box17503_7_gram419_left.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a9804280642084a14281a081908140818031)) = box17503_7_gram420_run0 := by decide +kernel

private def box17503_7_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram420_run0.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a980))).map Grid.toRows)
private def box17503_7_gram420_run8 : Option (Grid 11) := box17503_7_gram420_run8Rows.map Grid.ofRows
private theorem box17503_7_gram420_run8_eq : (box17503_7_gram420_run0.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a980)) = box17503_7_gram420_run8 := by decide +kernel

private def box17503_7_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram420_run8.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420))).map Grid.toRows)
private def box17503_7_gram420_run16 : Option (Grid 11) := box17503_7_gram420_run16Rows.map Grid.ofRows
private theorem box17503_7_gram420_run16_eq : (box17503_7_gram420_run8.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a274a1748172818671872184a021806420)) = box17503_7_gram420_run16 := by decide +kernel

private def box17503_7_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram420_run16.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a2))).map Grid.toRows)
private def box17503_7_gram420_run24 : Option (Grid 11) := box17503_7_gram420_run24Rows.map Grid.ofRows
private theorem box17503_7_gram420_run24_eq : (box17503_7_gram420_run16.bind (run row17503Orientation.signs 8 0x862121808240842061204276619491a2)) = box17503_7_gram420_run24 := by decide +kernel

private theorem box17503_7_gram420_run : box17503_7_gram419_left.bind (run row17503Orientation.signs 32 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a9804280642084a14281a081908140818031) = box17503_7_gram420_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a9804280642084a14281a081908140818031 box17503_7_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a980 box17503_7_gram420_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x862121808240842061204276619491a274a1748172818671872184a021806420 box17503_7_gram420_run16_eq (box17503_7_gram420_run24_eq)))

def box17503_7_gram420 : Tree 11 := .close 32 0x862121808240842061204276619491a274a1748172818671872184a021806420729682a5a28592a461948254a041a9804280642084a14281a081908140818031
private theorem box17503_7_gram420_checked : box17503_7_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram419_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram420_run (by decide +kernel)

private def box17503_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram419_right.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a980218091a8a09882a5a285a081908182318031))).map Grid.toRows)
private def box17503_7_gram421_run0 : Option (Grid 11) := box17503_7_gram421_run0Rows.map Grid.ofRows
private theorem box17503_7_gram421_run0_eq : (box17503_7_gram419_right.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a980218091a8a09882a5a285a081908182318031)) = box17503_7_gram421_run0 := by decide +kernel

private def box17503_7_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram421_run0.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a9802180))).map Grid.toRows)
private def box17503_7_gram421_run8 : Option (Grid 11) := box17503_7_gram421_run8Rows.map Grid.ofRows
private theorem box17503_7_gram421_run8_eq : (box17503_7_gram421_run0.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a9802180)) = box17503_7_gram421_run8 := by decide +kernel

private def box17503_7_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram421_run8.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980))).map Grid.toRows)
private def box17503_7_gram421_run16 : Option (Grid 11) := box17503_7_gram421_run16Rows.map Grid.ofRows
private theorem box17503_7_gram421_run16_eq : (box17503_7_gram421_run8.bind (run row17503Orientation.signs 8 0x8621218082408420612021a9429682a5a28561946084869292a18231a980)) = box17503_7_gram421_run16 := by decide +kernel

private def box17503_7_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram421_run16.bind (run row17503Orientation.signs 7 0x8621218082408420612021a94296))).map Grid.toRows)
private def box17503_7_gram421_run24 : Option (Grid 11) := box17503_7_gram421_run24Rows.map Grid.ofRows
private theorem box17503_7_gram421_run24_eq : (box17503_7_gram421_run16.bind (run row17503Orientation.signs 7 0x8621218082408420612021a94296)) = box17503_7_gram421_run24 := by decide +kernel

private theorem box17503_7_gram421_run : box17503_7_gram419_right.bind (run row17503Orientation.signs 31 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a980218091a8a09882a5a285a081908182318031) = box17503_7_gram421_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a980218091a8a09882a5a285a081908182318031 box17503_7_gram421_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a9802180 box17503_7_gram421_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8621218082408420612021a9429682a5a28561946084869292a18231a980 box17503_7_gram421_run16_eq (box17503_7_gram421_run24_eq)))

def box17503_7_gram421 : Tree 11 := .close 31 0x8621218082408420612021a9429682a5a28561946084869292a18231a980321064a982a5a28590818231a980218091a8a09882a5a285a081908182318031
private theorem box17503_7_gram421_checked : box17503_7_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram419_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram421_run (by decide +kernel)

def box17503_7_gram419 : Tree 11 := .split 6 0x84a0a041904191a8408184a0 1 8 (74859461473427) box17503_7_gram420 box17503_7_gram421
private theorem box17503_7_gram419_checked : box17503_7_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram418_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram419_run box17503_7_gram419_left_eq box17503_7_gram419_right_eq box17503_7_gram420_checked box17503_7_gram421_checked

private theorem box17503_7_gram422_run : box17503_7_gram418_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram418_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram418_right

private def box17503_7_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram418_right 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram422_left : Option (Grid 11) := box17503_7_gram422_leftRows.map Grid.ofRows
private theorem box17503_7_gram422_left_eq : splitChild? row17503Orientation.signs box17503_7_gram418_right 0 0 1 8 (74859461473427) false = box17503_7_gram422_left := by decide +kernel

private def box17503_7_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram418_right 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram422_right : Option (Grid 11) := box17503_7_gram422_rightRows.map Grid.ofRows
private theorem box17503_7_gram422_right_eq : splitChild? row17503Orientation.signs box17503_7_gram418_right 0 0 1 8 (74859461473427) true = box17503_7_gram422_right := by decide +kernel

private def box17503_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram422_left.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254a0814081a0414280218084a140818031))).map Grid.toRows)
private def box17503_7_gram423_run0 : Option (Grid 11) := box17503_7_gram423_run0Rows.map Grid.ofRows
private theorem box17503_7_gram423_run0_eq : (box17503_7_gram422_left.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254a0814081a0414280218084a140818031)) = box17503_7_gram423_run0 := by decide +kernel

private def box17503_7_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram423_run0.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254))).map Grid.toRows)
private def box17503_7_gram423_run8 : Option (Grid 11) := box17503_7_gram423_run8Rows.map Grid.ofRows
private theorem box17503_7_gram423_run8_eq : (box17503_7_gram423_run0.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254)) = box17503_7_gram423_run8 := by decide +kernel

private def box17503_7_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram423_run8.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a28560848692))).map Grid.toRows)
private def box17503_7_gram423_run16 : Option (Grid 11) := box17503_7_gram423_run16Rows.map Grid.ofRows
private theorem box17503_7_gram423_run16_eq : (box17503_7_gram423_run8.bind (run row17503Orientation.signs 8 0x92646492648292814280218082406420429682a5a28560848692)) = box17503_7_gram423_run16 := by decide +kernel

private def box17503_7_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram423_run16.bind (run row17503Orientation.signs 5 0x92646492648292814280))).map Grid.toRows)
private def box17503_7_gram423_run24 : Option (Grid 11) := box17503_7_gram423_run24Rows.map Grid.ofRows
private theorem box17503_7_gram423_run24_eq : (box17503_7_gram423_run16.bind (run row17503Orientation.signs 5 0x92646492648292814280)) = box17503_7_gram423_run24 := by decide +kernel

private theorem box17503_7_gram423_run : box17503_7_gram422_left.bind (run row17503Orientation.signs 29 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254a0814081a0414280218084a140818031) = box17503_7_gram423_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254a0814081a0414280218084a140818031 box17503_7_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254 box17503_7_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92646492648292814280218082406420429682a5a28560848692 box17503_7_gram423_run16_eq (box17503_7_gram423_run24_eq)))

def box17503_7_gram423 : Tree 11 := .close 29 0x92646492648292814280218082406420429682a5a285608486929281408184a082a0642082a5a2858254a0814081a0414280218084a140818031
private theorem box17503_7_gram423_checked : box17503_7_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram422_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram423_run (by decide +kernel)

private def box17503_7_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram422_right.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a0419041823132104081218082a5a28584a182318031))).map Grid.toRows)
private def box17503_7_gram424_run0 : Option (Grid 11) := box17503_7_gram424_run0Rows.map Grid.ofRows
private theorem box17503_7_gram424_run0_eq : (box17503_7_gram422_right.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a0419041823132104081218082a5a28584a182318031)) = box17503_7_gram424_run0 := by decide +kernel

private def box17503_7_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram424_run0.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a04190418231))).map Grid.toRows)
private def box17503_7_gram424_run8 : Option (Grid 11) := box17503_7_gram424_run8Rows.map Grid.ofRows
private theorem box17503_7_gram424_run8_eq : (box17503_7_gram424_run0.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a04190418231)) = box17503_7_gram424_run8 := by decide +kernel

private def box17503_7_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram424_run8.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a082))).map Grid.toRows)
private def box17503_7_gram424_run16 : Option (Grid 11) := box17503_7_gram424_run16Rows.map Grid.ofRows
private theorem box17503_7_gram424_run16_eq : (box17503_7_gram424_run8.bind (run row17503Orientation.signs 8 0x8420429682a564808692605292a1a9418231321050a8a28591a2a082)) = box17503_7_gram424_run16 := by decide +kernel

private def box17503_7_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram424_run16.bind (run row17503Orientation.signs 6 0x8420429682a5648086926052))).map Grid.toRows)
private def box17503_7_gram424_run24 : Option (Grid 11) := box17503_7_gram424_run24Rows.map Grid.ofRows
private theorem box17503_7_gram424_run24_eq : (box17503_7_gram424_run16.bind (run row17503Orientation.signs 6 0x8420429682a5648086926052)) = box17503_7_gram424_run24 := by decide +kernel

private theorem box17503_7_gram424_run : box17503_7_gram422_right.bind (run row17503Orientation.signs 30 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a0419041823132104081218082a5a28584a182318031) = box17503_7_gram424_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a0419041823132104081218082a5a28584a182318031 box17503_7_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a04190418231 box17503_7_gram424_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8420429682a564808692605292a1a9418231321050a8a28591a2a082 box17503_7_gram424_run16_eq (box17503_7_gram424_run24_eq)))

def box17503_7_gram424 : Tree 11 := .close 30 0x8420429682a564808692605292a1a9418231321050a8a28591a2a0828231a980218082a5a285a0419041823132104081218082a5a28584a182318031
private theorem box17503_7_gram424_checked : box17503_7_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram422_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram424_run (by decide +kernel)

def box17503_7_gram422 : Tree 11 := .split 0 0x0 1 8 (74859461473427) box17503_7_gram423 box17503_7_gram424
private theorem box17503_7_gram422_checked : box17503_7_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram418_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram422_run box17503_7_gram422_left_eq box17503_7_gram422_right_eq box17503_7_gram423_checked box17503_7_gram424_checked

def box17503_7_gram418 : Tree 11 := .split 6 0x42a1a0414210408191a484a1 8 10 (-172313925735363) box17503_7_gram419 box17503_7_gram422
private theorem box17503_7_gram418_checked : box17503_7_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram418_run box17503_7_gram418_left_eq box17503_7_gram418_right_eq box17503_7_gram419_checked box17503_7_gram422_checked

def box17503_7_gram410 : Tree 11 := .split 3 0x321021808031 1 10 (121628468289456) box17503_7_gram411 box17503_7_gram418
private theorem box17503_7_gram410_checked : box17503_7_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram410_run box17503_7_gram410_left_eq box17503_7_gram410_right_eq box17503_7_gram411_checked box17503_7_gram418_checked

def box17503_7_gram400 : Tree 11 := .split 9 0x82a5a28582a5a28582a5a28582a5a28582a5 1 8 (50300022876450) box17503_7_gram401 box17503_7_gram410
theorem box17503_7_gram400_checked : box17503_7_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram399_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram400_run box17503_7_gram400_left_eq box17503_7_gram400_right_eq box17503_7_gram401_checked box17503_7_gram410_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

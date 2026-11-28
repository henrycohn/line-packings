module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram606_run : box17503_13_gram562_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram562_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram562_right

private def box17503_13_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_right 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram606_left : Option (Grid 11) := box17503_13_gram606_leftRows.map Grid.ofRows
private theorem box17503_13_gram606_left_eq : splitChild? row17503Orientation.signs box17503_13_gram562_right 0 0 1 8 (176191523173517) false = box17503_13_gram606_left := by decide +kernel

private def box17503_13_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram562_right 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram606_right : Option (Grid 11) := box17503_13_gram606_rightRows.map Grid.ofRows
private theorem box17503_13_gram606_right_eq : splitChild? row17503Orientation.signs box17503_13_gram562_right 0 0 1 8 (176191523173517) true = box17503_13_gram606_right := by decide +kernel

private def box17503_13_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram606_left.bind (run row17503Orientation.signs 7 0x5183a08153a89183a083a3818031))).map Grid.toRows)
private def box17503_13_gram607_run0 : Option (Grid 11) := box17503_13_gram607_run0Rows.map Grid.ofRows
private theorem box17503_13_gram607_run0_eq : (box17503_13_gram606_left.bind (run row17503Orientation.signs 7 0x5183a08153a89183a083a3818031)) = box17503_13_gram607_run0 := by decide +kernel

private theorem box17503_13_gram607_run : box17503_13_gram606_left.bind (run row17503Orientation.signs 7 0x5183a08153a89183a083a3818031) = box17503_13_gram607_run0 :=
  box17503_13_gram607_run0_eq

private def box17503_13_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram607_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram607_left : Option (Grid 11) := box17503_13_gram607_leftRows.map Grid.ofRows
private theorem box17503_13_gram607_left_eq : splitChild? row17503Orientation.signs box17503_13_gram607_run0 0 0 1 10 (88835589508000) false = box17503_13_gram607_left := by decide +kernel

private def box17503_13_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram607_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram607_right : Option (Grid 11) := box17503_13_gram607_rightRows.map Grid.ofRows
private theorem box17503_13_gram607_right_eq : splitChild? row17503Orientation.signs box17503_13_gram607_run0 0 0 1 10 (88835589508000) true = box17503_13_gram607_right := by decide +kernel

private def box17503_13_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram607_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081a25151a8918487a384a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram608_run0 : Option (Grid 11) := box17503_13_gram608_run0Rows.map Grid.ofRows
private theorem box17503_13_gram608_run0_eq : (box17503_13_gram607_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081a25151a8918487a384a154a1a381a081)) = box17503_13_gram608_run0 := by decide +kernel

private def box17503_13_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram608_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081))).map Grid.toRows)
private def box17503_13_gram608_run8 : Option (Grid 11) := box17503_13_gram608_run8Rows.map Grid.ofRows
private theorem box17503_13_gram608_run8_eq : (box17503_13_gram608_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081)) = box17503_13_gram608_run8 := by decide +kernel

private def box17503_13_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram608_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a8))).map Grid.toRows)
private def box17503_13_gram608_run16 : Option (Grid 11) := box17503_13_gram608_run16Rows.map Grid.ofRows
private theorem box17503_13_gram608_run16_eq : (box17503_13_gram608_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a8)) = box17503_13_gram608_run16 := by decide +kernel

private def box17503_13_gram608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram608_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a1))).map Grid.toRows)
private def box17503_13_gram608_run24 : Option (Grid 11) := box17503_13_gram608_run24Rows.map Grid.ofRows
private theorem box17503_13_gram608_run24_eq : (box17503_13_gram608_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a1)) = box17503_13_gram608_run24 := by decide +kernel

private def box17503_13_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram608_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a0))).map Grid.toRows)
private def box17503_13_gram608_run32 : Option (Grid 11) := box17503_13_gram608_run32Rows.map Grid.ofRows
private theorem box17503_13_gram608_run32_eq : (box17503_13_gram608_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a0)) = box17503_13_gram608_run32 := by decide +kernel

private def box17503_13_gram608_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram608_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4))).map Grid.toRows)
private def box17503_13_gram608_run40 : Option (Grid 11) := box17503_13_gram608_run40Rows.map Grid.ofRows
private theorem box17503_13_gram608_run40_eq : (box17503_13_gram608_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728597a491a4)) = box17503_13_gram608_run40 := by decide +kernel

private theorem box17503_13_gram608_run : box17503_13_gram607_left.bind (run row17503Orientation.signs 48 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081a25151a8918487a384a154a1a381a081) = box17503_13_gram608_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081a25151a8918487a384a154a1a381a081 box17503_13_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081 box17503_13_gram608_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a8 box17503_13_gram608_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a1 box17503_13_gram608_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a0 box17503_13_gram608_run32_eq (box17503_13_gram608_run40_eq)))))

def box17503_13_gram608 : Tree 11 := .close 48 0x21a7219772969276a285728597a491a4976275a192a1a2517251a92182a021a051879276a28572859184a974918375a174a197819381745184a082a075a871a85187a0879183708387a175a193814081a25151a8918487a384a154a1a381a081
private theorem box17503_13_gram608_checked : box17503_13_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram607_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram608_run (by decide +kernel)

private def box17503_13_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram607_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a1a25151a8518353a8a371))).map Grid.toRows)
private def box17503_13_gram609_run0 : Option (Grid 11) := box17503_13_gram609_run0Rows.map Grid.ofRows
private theorem box17503_13_gram609_run0_eq : (box17503_13_gram607_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a1a25151a8518353a8a371)) = box17503_13_gram609_run0 := by decide +kernel

private def box17503_13_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram609_run0.bind (run row17503Orientation.signs 2 0x87a17451))).map Grid.toRows)
private def box17503_13_gram609_run8 : Option (Grid 11) := box17503_13_gram609_run8Rows.map Grid.ofRows
private theorem box17503_13_gram609_run8_eq : (box17503_13_gram609_run0.bind (run row17503Orientation.signs 2 0x87a17451)) = box17503_13_gram609_run8 := by decide +kernel

private theorem box17503_13_gram609_run : box17503_13_gram607_right.bind (run row17503Orientation.signs 10 0x87a1745187a575a154a1a25151a8518353a8a371) = box17503_13_gram609_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a1745187a575a154a1a25151a8518353a8a371 box17503_13_gram609_run0_eq (box17503_13_gram609_run8_eq)

private def box17503_13_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram609_run8 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram609_left : Option (Grid 11) := box17503_13_gram609_leftRows.map Grid.ofRows
private theorem box17503_13_gram609_left_eq : splitChild? row17503Orientation.signs box17503_13_gram609_run8 0 0 8 10 (-64079977208828) false = box17503_13_gram609_left := by decide +kernel

private def box17503_13_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram609_run8 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram609_right : Option (Grid 11) := box17503_13_gram609_rightRows.map Grid.ofRows
private theorem box17503_13_gram609_right_eq : splitChild? row17503Orientation.signs box17503_13_gram609_run8 0 0 8 10 (-64079977208828) true = box17503_13_gram609_right := by decide +kernel

private def box17503_13_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram609_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0a08791839381a25151a870a8918484a1))).map Grid.toRows)
private def box17503_13_gram610_run0 : Option (Grid 11) := box17503_13_gram610_run0Rows.map Grid.ofRows
private theorem box17503_13_gram610_run0_eq : (box17503_13_gram609_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0a08791839381a25151a870a8918484a1)) = box17503_13_gram610_run0 := by decide +kernel

private def box17503_13_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram610_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0))).map Grid.toRows)
private def box17503_13_gram610_run8 : Option (Grid 11) := box17503_13_gram610_run8Rows.map Grid.ofRows
private theorem box17503_13_gram610_run8_eq : (box17503_13_gram610_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0)) = box17503_13_gram610_run8 := by decide +kernel

private def box17503_13_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram610_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram610_run16 : Option (Grid 11) := box17503_13_gram610_run16Rows.map Grid.ofRows
private theorem box17503_13_gram610_run16_eq : (box17503_13_gram610_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_13_gram610_run16 := by decide +kernel

private theorem box17503_13_gram610_run : box17503_13_gram609_left.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0a08791839381a25151a870a8918484a1) = box17503_13_gram610_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0a08791839381a25151a870a8918484a1 box17503_13_gram610_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0 box17503_13_gram610_run8_eq (box17503_13_gram610_run16_eq))

private def box17503_13_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram610_run16 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram610_left : Option (Grid 11) := box17503_13_gram610_leftRows.map Grid.ofRows
private theorem box17503_13_gram610_left_eq : splitChild? row17503Orientation.signs box17503_13_gram610_run16 0 0 1 8 (164169362333132) false = box17503_13_gram610_left := by decide +kernel

private def box17503_13_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram610_run16 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram610_right : Option (Grid 11) := box17503_13_gram610_rightRows.map Grid.ofRows
private theorem box17503_13_gram610_right_eq : splitChild? row17503Orientation.signs box17503_13_gram610_run16 0 0 1 8 (164169362333132) true = box17503_13_gram610_right := by decide +kernel

private def box17503_13_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram610_left.bind (run row17503Orientation.signs 8 0x932121a0321021a99276918484a172a1a98197819381a08121a0))).map Grid.toRows)
private def box17503_13_gram611_run0 : Option (Grid 11) := box17503_13_gram611_run0Rows.map Grid.ofRows
private theorem box17503_13_gram611_run0_eq : (box17503_13_gram610_left.bind (run row17503Orientation.signs 8 0x932121a0321021a99276918484a172a1a98197819381a08121a0)) = box17503_13_gram611_run0 := by decide +kernel

private def box17503_13_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram611_run0.bind (run row17503Orientation.signs 5 0x932121a0321021a99276))).map Grid.toRows)
private def box17503_13_gram611_run8 : Option (Grid 11) := box17503_13_gram611_run8Rows.map Grid.ofRows
private theorem box17503_13_gram611_run8_eq : (box17503_13_gram611_run0.bind (run row17503Orientation.signs 5 0x932121a0321021a99276)) = box17503_13_gram611_run8 := by decide +kernel

private theorem box17503_13_gram611_run : box17503_13_gram610_left.bind (run row17503Orientation.signs 13 0x932121a0321021a99276918484a172a1a98197819381a08121a0) = box17503_13_gram611_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x932121a0321021a99276918484a172a1a98197819381a08121a0 box17503_13_gram611_run0_eq (box17503_13_gram611_run8_eq)

def box17503_13_gram611 : Tree 11 := .close 13 0x932121a0321021a99276918484a172a1a98197819381a08121a0
private theorem box17503_13_gram611_checked : box17503_13_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram611_run (by decide +kernel)

private def box17503_13_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram610_right.bind (run row17503Orientation.signs 8 0x9183934242a19381438121a032404298a08792769184918384a192a172a1a98197814381a0814081803182a021a0))).map Grid.toRows)
private def box17503_13_gram612_run0 : Option (Grid 11) := box17503_13_gram612_run0Rows.map Grid.ofRows
private theorem box17503_13_gram612_run0_eq : (box17503_13_gram610_right.bind (run row17503Orientation.signs 8 0x9183934242a19381438121a032404298a08792769184918384a192a172a1a98197814381a0814081803182a021a0)) = box17503_13_gram612_run0 := by decide +kernel

private def box17503_13_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram612_run0.bind (run row17503Orientation.signs 8 0x9183934242a19381438121a032404298a08792769184918384a192a172a1))).map Grid.toRows)
private def box17503_13_gram612_run8 : Option (Grid 11) := box17503_13_gram612_run8Rows.map Grid.ofRows
private theorem box17503_13_gram612_run8_eq : (box17503_13_gram612_run0.bind (run row17503Orientation.signs 8 0x9183934242a19381438121a032404298a08792769184918384a192a172a1)) = box17503_13_gram612_run8 := by decide +kernel

private def box17503_13_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram612_run8.bind (run row17503Orientation.signs 7 0x9183934242a19381438121a03240))).map Grid.toRows)
private def box17503_13_gram612_run16 : Option (Grid 11) := box17503_13_gram612_run16Rows.map Grid.ofRows
private theorem box17503_13_gram612_run16_eq : (box17503_13_gram612_run8.bind (run row17503Orientation.signs 7 0x9183934242a19381438121a03240)) = box17503_13_gram612_run16 := by decide +kernel

private theorem box17503_13_gram612_run : box17503_13_gram610_right.bind (run row17503Orientation.signs 23 0x9183934242a19381438121a032404298a08792769184918384a192a172a1a98197814381a0814081803182a021a0) = box17503_13_gram612_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9183934242a19381438121a032404298a08792769184918384a192a172a1a98197814381a0814081803182a021a0 box17503_13_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a19381438121a032404298a08792769184918384a192a172a1 box17503_13_gram612_run8_eq (box17503_13_gram612_run16_eq))

def box17503_13_gram612 : Tree 11 := .close 23 0x9183934242a19381438121a032404298a08792769184918384a192a172a1a98197814381a0814081803182a021a0
private theorem box17503_13_gram612_checked : box17503_13_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram610_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram612_run (by decide +kernel)

def box17503_13_gram610 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28591839381425182a0a08791839381a25151a870a8918484a1 1 8 (164169362333132) box17503_13_gram611 box17503_13_gram612
private theorem box17503_13_gram610_checked : box17503_13_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram610_run box17503_13_gram610_left_eq box17503_13_gram610_right_eq box17503_13_gram611_checked box17503_13_gram612_checked

private def box17503_13_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram609_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a850a8a0879184708387a184a140a1a081))).map Grid.toRows)
private def box17503_13_gram613_run0 : Option (Grid 11) := box17503_13_gram613_run0Rows.map Grid.ofRows
private theorem box17503_13_gram613_run0_eq : (box17503_13_gram609_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a850a8a0879184708387a184a140a1a081)) = box17503_13_gram613_run0 := by decide +kernel

private def box17503_13_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram613_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a8))).map Grid.toRows)
private def box17503_13_gram613_run8 : Option (Grid 11) := box17503_13_gram613_run8Rows.map Grid.ofRows
private theorem box17503_13_gram613_run8_eq : (box17503_13_gram613_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a8)) = box17503_13_gram613_run8 := by decide +kernel

private def box17503_13_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram613_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a1))).map Grid.toRows)
private def box17503_13_gram613_run16 : Option (Grid 11) := box17503_13_gram613_run16Rows.map Grid.ofRows
private theorem box17503_13_gram613_run16_eq : (box17503_13_gram613_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a1)) = box17503_13_gram613_run16 := by decide +kernel

private def box17503_13_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram613_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a28572859184))).map Grid.toRows)
private def box17503_13_gram613_run24 : Option (Grid 11) := box17503_13_gram613_run24Rows.map Grid.ofRows
private theorem box17503_13_gram613_run24_eq : (box17503_13_gram613_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a0958021a99276a28572859184)) = box17503_13_gram613_run24 := by decide +kernel

private def box17503_13_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram613_run24.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_13_gram613_run32 : Option (Grid 11) := box17503_13_gram613_run32Rows.map Grid.ofRows
private theorem box17503_13_gram613_run32_eq : (box17503_13_gram613_run24.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_13_gram613_run32 := by decide +kernel

private theorem box17503_13_gram613_run : box17503_13_gram609_right.bind (run row17503Orientation.signs 35 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a850a8a0879184708387a184a140a1a081) = box17503_13_gram613_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a850a8a0879184708387a184a140a1a081 box17503_13_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a8 box17503_13_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a1 box17503_13_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a92121a0958021a99276a28572859184 box17503_13_gram613_run24_eq (box17503_13_gram613_run32_eq))))

def box17503_13_gram613 : Tree 11 := .close 35 0x905295a192a1a92121a0958021a99276a285728591849084a974978184a082a0a285918375a174a140a19381904182a075a871a851a850a8a0879184708387a184a140a1a081
private theorem box17503_13_gram613_checked : box17503_13_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram609_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram613_run (by decide +kernel)

def box17503_13_gram609 : Tree 11 := .split 10 0x87a1745187a575a154a1a25151a8518353a8a371 8 10 (-64079977208828) box17503_13_gram610 box17503_13_gram613
private theorem box17503_13_gram609_checked : box17503_13_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram609_run box17503_13_gram609_left_eq box17503_13_gram609_right_eq box17503_13_gram610_checked box17503_13_gram613_checked

def box17503_13_gram607 : Tree 11 := .split 7 0x5183a08153a89183a083a3818031 1 10 (88835589508000) box17503_13_gram608 box17503_13_gram609
private theorem box17503_13_gram607_checked : box17503_13_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram606_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram607_run box17503_13_gram607_left_eq box17503_13_gram607_right_eq box17503_13_gram608_checked box17503_13_gram609_checked

private def box17503_13_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram606_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_13_gram614_run0 : Option (Grid 11) := box17503_13_gram614_run0Rows.map Grid.ofRows
private theorem box17503_13_gram614_run0_eq : (box17503_13_gram606_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_13_gram614_run0 := by decide +kernel

private theorem box17503_13_gram614_run : box17503_13_gram606_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_13_gram614_run0 :=
  box17503_13_gram614_run0_eq

private def box17503_13_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram614_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram614_left : Option (Grid 11) := box17503_13_gram614_leftRows.map Grid.ofRows
private theorem box17503_13_gram614_left_eq : splitChild? row17503Orientation.signs box17503_13_gram614_run0 0 0 1 10 (88835589508000) false = box17503_13_gram614_left := by decide +kernel

private def box17503_13_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram614_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram614_right : Option (Grid 11) := box17503_13_gram614_rightRows.map Grid.ofRows
private theorem box17503_13_gram614_right_eq : splitChild? row17503Orientation.signs box17503_13_gram614_run0 0 0 1 10 (88835589508000) true = box17503_13_gram614_right := by decide +kernel

private def box17503_13_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram614_left.bind (run row17503Orientation.signs 2 0x438184a1))).map Grid.toRows)
private def box17503_13_gram615_run0 : Option (Grid 11) := box17503_13_gram615_run0Rows.map Grid.ofRows
private theorem box17503_13_gram615_run0_eq : (box17503_13_gram614_left.bind (run row17503Orientation.signs 2 0x438184a1)) = box17503_13_gram615_run0 := by decide +kernel

private theorem box17503_13_gram615_run : box17503_13_gram614_left.bind (run row17503Orientation.signs 2 0x438184a1) = box17503_13_gram615_run0 :=
  box17503_13_gram615_run0_eq

private def box17503_13_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram615_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram615_left : Option (Grid 11) := box17503_13_gram615_leftRows.map Grid.ofRows
private theorem box17503_13_gram615_left_eq : splitChild? row17503Orientation.signs box17503_13_gram615_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram615_left := by decide +kernel

private def box17503_13_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram615_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram615_right : Option (Grid 11) := box17503_13_gram615_rightRows.map Grid.ofRows
private theorem box17503_13_gram615_right_eq : splitChild? row17503Orientation.signs box17503_13_gram615_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram615_right := by decide +kernel

private def box17503_13_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram615_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a5938475a151a8918484a1))).map Grid.toRows)
private def box17503_13_gram616_run0 : Option (Grid 11) := box17503_13_gram616_run0Rows.map Grid.ofRows
private theorem box17503_13_gram616_run0_eq : (box17503_13_gram615_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a5938475a151a8918484a1)) = box17503_13_gram616_run0 := by decide +kernel

private def box17503_13_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram616_run0.bind (run row17503Orientation.signs 3 0x75a8a0879183))).map Grid.toRows)
private def box17503_13_gram616_run8 : Option (Grid 11) := box17503_13_gram616_run8Rows.map Grid.ofRows
private theorem box17503_13_gram616_run8_eq : (box17503_13_gram616_run0.bind (run row17503Orientation.signs 3 0x75a8a0879183)) = box17503_13_gram616_run8 := by decide +kernel

private theorem box17503_13_gram616_run : box17503_13_gram615_left.bind (run row17503Orientation.signs 11 0x75a8a0879183708387a187a5938475a151a8918484a1) = box17503_13_gram616_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a8a0879183708387a187a5938475a151a8918484a1 box17503_13_gram616_run0_eq (box17503_13_gram616_run8_eq)

private def box17503_13_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram616_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram616_left : Option (Grid 11) := box17503_13_gram616_leftRows.map Grid.ofRows
private theorem box17503_13_gram616_left_eq : splitChild? row17503Orientation.signs box17503_13_gram616_run8 0 0 1 8 (188213684013902) false = box17503_13_gram616_left := by decide +kernel

private def box17503_13_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram616_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram616_right : Option (Grid 11) := box17503_13_gram616_rightRows.map Grid.ofRows
private theorem box17503_13_gram616_right_eq : splitChild? row17503Orientation.signs box17503_13_gram616_run8 0 0 1 8 (188213684013902) true = box17503_13_gram616_right := by decide +kernel

private def box17503_13_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram616_left.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184918387a184a193814381a08140818031))).map Grid.toRows)
private def box17503_13_gram617_run0 : Option (Grid 11) := box17503_13_gram617_run0Rows.map Grid.ofRows
private theorem box17503_13_gram617_run0_eq : (box17503_13_gram616_left.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184918387a184a193814381a08140818031)) = box17503_13_gram617_run0 := by decide +kernel

private def box17503_13_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram617_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184))).map Grid.toRows)
private def box17503_13_gram617_run8 : Option (Grid 11) := box17503_13_gram617_run8Rows.map Grid.ofRows
private theorem box17503_13_gram617_run8_eq : (box17503_13_gram617_run0.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184)) = box17503_13_gram617_run8 := by decide +kernel

private def box17503_13_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram617_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031))).map Grid.toRows)
private def box17503_13_gram617_run16 : Option (Grid 11) := box17503_13_gram617_run16Rows.map Grid.ofRows
private theorem box17503_13_gram617_run16_eq : (box17503_13_gram617_run8.bind (run row17503Orientation.signs 8 0x8094905292a121a092769183954397a154a1a9819781a25172519031)) = box17503_13_gram617_run16 := by decide +kernel

private def box17503_13_gram617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram617_run16.bind (run row17503Orientation.signs 6 0x8094905292a121a092769183))).map Grid.toRows)
private def box17503_13_gram617_run24 : Option (Grid 11) := box17503_13_gram617_run24Rows.map Grid.ofRows
private theorem box17503_13_gram617_run24_eq : (box17503_13_gram617_run16.bind (run row17503Orientation.signs 6 0x8094905292a121a092769183)) = box17503_13_gram617_run24 := by decide +kernel

private theorem box17503_13_gram617_run : box17503_13_gram616_left.bind (run row17503Orientation.signs 30 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184918387a184a193814381a08140818031) = box17503_13_gram617_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184918387a184a193814381a08140818031 box17503_13_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184 box17503_13_gram617_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a121a092769183954397a154a1a9819781a25172519031 box17503_13_gram617_run16_eq (box17503_13_gram617_run24_eq)))

def box17503_13_gram617 : Tree 11 := .close 30 0x8094905292a121a092769183954397a154a1a9819781a25172519031215075a853a851a850a8a08793849184918387a184a193814381a08140818031
private theorem box17503_13_gram617_checked : box17503_13_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram616_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram617_run (by decide +kernel)

private def box17503_13_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram616_right.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381a25151a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram618_run0 : Option (Grid 11) := box17503_13_gram618_run0Rows.map Grid.ofRows
private theorem box17503_13_gram618_run0_eq : (box17503_13_gram616_right.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381a25151a89384918484a14381a0818031)) = box17503_13_gram618_run0 := by decide +kernel

private def box17503_13_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram618_run0.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381))).map Grid.toRows)
private def box17503_13_gram618_run8 : Option (Grid 11) := box17503_13_gram618_run8Rows.map Grid.ofRows
private theorem box17503_13_gram618_run8_eq : (box17503_13_gram618_run0.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381)) = box17503_13_gram618_run8 := by decide +kernel

private def box17503_13_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram618_run8.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram618_run16 : Option (Grid 11) := box17503_13_gram618_run16Rows.map Grid.ofRows
private theorem box17503_13_gram618_run16_eq : (box17503_13_gram618_run8.bind (run row17503Orientation.signs 8 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram618_run16 := by decide +kernel

private def box17503_13_gram618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram618_run16.bind (run row17503Orientation.signs 5 0x53a8a285a32182a021a0))).map Grid.toRows)
private def box17503_13_gram618_run24 : Option (Grid 11) := box17503_13_gram618_run24Rows.map Grid.ofRows
private theorem box17503_13_gram618_run24_eq : (box17503_13_gram618_run16.bind (run row17503Orientation.signs 5 0x53a8a285a32182a021a0)) = box17503_13_gram618_run24 := by decide +kernel

private theorem box17503_13_gram618_run : box17503_13_gram616_right.bind (run row17503Orientation.signs 29 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381a25151a89384918484a14381a0818031) = box17503_13_gram618_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381a25151a89384918484a14381a0818031 box17503_13_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381 box17503_13_gram618_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram618_run16_eq (box17503_13_gram618_run24_eq)))

private def box17503_13_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram618_run24 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram618_left : Option (Grid 11) := box17503_13_gram618_leftRows.map Grid.ofRows
private theorem box17503_13_gram618_left_eq : splitChild? row17503Orientation.signs box17503_13_gram618_run24 0 0 1 10 (82646686433206) false = box17503_13_gram618_left := by decide +kernel

private def box17503_13_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram618_run24 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram618_right : Option (Grid 11) := box17503_13_gram618_rightRows.map Grid.ofRows
private theorem box17503_13_gram618_right_eq : splitChild? row17503Orientation.signs box17503_13_gram618_run24 0 0 1 10 (82646686433206) true = box17503_13_gram618_right := by decide +kernel

private def box17503_13_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram618_left.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a184a154a192a1a0817251a94182a021a0))).map Grid.toRows)
private def box17503_13_gram619_run0 : Option (Grid 11) := box17503_13_gram619_run0Rows.map Grid.ofRows
private theorem box17503_13_gram619_run0_eq : (box17503_13_gram618_left.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a184a154a192a1a0817251a94182a021a0)) = box17503_13_gram619_run0 := by decide +kernel

private def box17503_13_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram619_run0.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a1))).map Grid.toRows)
private def box17503_13_gram619_run8 : Option (Grid 11) := box17503_13_gram619_run8Rows.map Grid.ofRows
private theorem box17503_13_gram619_run8_eq : (box17503_13_gram619_run0.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a1)) = box17503_13_gram619_run8 := by decide +kernel

private def box17503_13_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram619_run8.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8))).map Grid.toRows)
private def box17503_13_gram619_run16 : Option (Grid 11) := box17503_13_gram619_run16Rows.map Grid.ofRows
private theorem box17503_13_gram619_run16_eq : (box17503_13_gram619_run8.bind (run row17503Orientation.signs 8 0x925195419521542121a0512021a951a850a8)) = box17503_13_gram619_run16 := by decide +kernel

private def box17503_13_gram619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram619_run16.bind (run row17503Orientation.signs 1 0x9251))).map Grid.toRows)
private def box17503_13_gram619_run24 : Option (Grid 11) := box17503_13_gram619_run24Rows.map Grid.ofRows
private theorem box17503_13_gram619_run24_eq : (box17503_13_gram619_run16.bind (run row17503Orientation.signs 1 0x9251)) = box17503_13_gram619_run24 := by decide +kernel

private theorem box17503_13_gram619_run : box17503_13_gram618_left.bind (run row17503Orientation.signs 25 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a184a154a192a1a0817251a94182a021a0) = box17503_13_gram619_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a184a154a192a1a0817251a94182a021a0 box17503_13_gram619_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a1 box17503_13_gram619_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x925195419521542121a0512021a951a850a8 box17503_13_gram619_run16_eq (box17503_13_gram619_run24_eq)))

def box17503_13_gram619 : Tree 11 := .close 25 0x925195419521542121a0512021a951a850a8429892769785a2859184954387a175a184a154a192a1a0817251a94182a021a0
private theorem box17503_13_gram619_checked : box17503_13_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram618_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram619_run (by decide +kernel)

private def box17503_13_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram618_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a9419384918484a1))).map Grid.toRows)
private def box17503_13_gram620_run0 : Option (Grid 11) := box17503_13_gram620_run0Rows.map Grid.ofRows
private theorem box17503_13_gram620_run0_eq : (box17503_13_gram618_right.bind (run row17503Orientation.signs 8 0x92769285954397a154a17251a9419384918484a1)) = box17503_13_gram620_run0 := by decide +kernel

private def box17503_13_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram620_run0.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_13_gram620_run8 : Option (Grid 11) := box17503_13_gram620_run8Rows.map Grid.ofRows
private theorem box17503_13_gram620_run8_eq : (box17503_13_gram620_run0.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_13_gram620_run8 := by decide +kernel

private theorem box17503_13_gram620_run : box17503_13_gram618_right.bind (run row17503Orientation.signs 10 0x92769285954397a154a17251a9419384918484a1) = box17503_13_gram620_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x92769285954397a154a17251a9419384918484a1 box17503_13_gram620_run0_eq (box17503_13_gram620_run8_eq)

def box17503_13_gram620 : Tree 11 := .close 10 0x92769285954397a154a17251a9419384918484a1
private theorem box17503_13_gram620_checked : box17503_13_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram618_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram620_run (by decide +kernel)

def box17503_13_gram618 : Tree 11 := .split 29 0x53a8a285a32182a021a0a28582a0a28582a0a28582a0a28582a0a285425182a09384918375a154a14381a25151a89384918484a14381a0818031 1 10 (82646686433206) box17503_13_gram619 box17503_13_gram620
private theorem box17503_13_gram618_checked : box17503_13_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram618_run box17503_13_gram618_left_eq box17503_13_gram618_right_eq box17503_13_gram619_checked box17503_13_gram620_checked

def box17503_13_gram616 : Tree 11 := .split 11 0x75a8a0879183708387a187a5938475a151a8918484a1 1 8 (188213684013902) box17503_13_gram617 box17503_13_gram618
private theorem box17503_13_gram616_checked : box17503_13_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram615_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram616_run box17503_13_gram616_left_eq box17503_13_gram616_right_eq box17503_13_gram617_checked box17503_13_gram618_checked

private def box17503_13_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram615_right.bind (run row17503Orientation.signs 8 0xa087708387a1745187a5918375a154a151a89384918484a1a081))).map Grid.toRows)
private def box17503_13_gram621_run0 : Option (Grid 11) := box17503_13_gram621_run0Rows.map Grid.ofRows
private theorem box17503_13_gram621_run0_eq : (box17503_13_gram615_right.bind (run row17503Orientation.signs 8 0xa087708387a1745187a5918375a154a151a89384918484a1a081)) = box17503_13_gram621_run0 := by decide +kernel

private def box17503_13_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram621_run0.bind (run row17503Orientation.signs 5 0xa087708387a1745187a5))).map Grid.toRows)
private def box17503_13_gram621_run8 : Option (Grid 11) := box17503_13_gram621_run8Rows.map Grid.ofRows
private theorem box17503_13_gram621_run8_eq : (box17503_13_gram621_run0.bind (run row17503Orientation.signs 5 0xa087708387a1745187a5)) = box17503_13_gram621_run8 := by decide +kernel

private theorem box17503_13_gram621_run : box17503_13_gram615_right.bind (run row17503Orientation.signs 13 0xa087708387a1745187a5918375a154a151a89384918484a1a081) = box17503_13_gram621_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa087708387a1745187a5918375a154a151a89384918484a1a081 box17503_13_gram621_run0_eq (box17503_13_gram621_run8_eq)

private def box17503_13_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram621_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram621_left : Option (Grid 11) := box17503_13_gram621_leftRows.map Grid.ofRows
private theorem box17503_13_gram621_left_eq : splitChild? row17503Orientation.signs box17503_13_gram621_run8 0 0 1 8 (188213684013902) false = box17503_13_gram621_left := by decide +kernel

private def box17503_13_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram621_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram621_right : Option (Grid 11) := box17503_13_gram621_rightRows.map Grid.ofRows
private theorem box17503_13_gram621_right_eq : splitChild? row17503Orientation.signs box17503_13_gram621_run8 0 0 1 8 (188213684013902) true = box17503_13_gram621_right := by decide +kernel

private def box17503_13_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram621_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_13_gram622_run0 : Option (Grid 11) := box17503_13_gram622_run0Rows.map Grid.ofRows
private theorem box17503_13_gram622_run0_eq : (box17503_13_gram621_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031)) = box17503_13_gram622_run0 := by decide +kernel

private def box17503_13_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram622_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184))).map Grid.toRows)
private def box17503_13_gram622_run8 : Option (Grid 11) := box17503_13_gram622_run8Rows.map Grid.ofRows
private theorem box17503_13_gram622_run8_eq : (box17503_13_gram622_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184)) = box17503_13_gram622_run8 := by decide +kernel

private def box17503_13_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram622_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a2517251))).map Grid.toRows)
private def box17503_13_gram622_run16 : Option (Grid 11) := box17503_13_gram622_run16Rows.map Grid.ofRows
private theorem box17503_13_gram622_run16_eq : (box17503_13_gram622_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a992769184a97474a19781a2517251)) = box17503_13_gram622_run16 := by decide +kernel

private def box17503_13_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram622_run16.bind (run row17503Orientation.signs 4 0x8051502121a05120))).map Grid.toRows)
private def box17503_13_gram622_run24 : Option (Grid 11) := box17503_13_gram622_run24Rows.map Grid.ofRows
private theorem box17503_13_gram622_run24_eq : (box17503_13_gram622_run16.bind (run row17503Orientation.signs 4 0x8051502121a05120)) = box17503_13_gram622_run24 := by decide +kernel

private theorem box17503_13_gram622_run : box17503_13_gram621_left.bind (run row17503Orientation.signs 28 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031) = box17503_13_gram622_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031 box17503_13_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a0879184 box17503_13_gram622_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8051502121a0512021a992769184a97474a19781a2517251 box17503_13_gram622_run16_eq (box17503_13_gram622_run24_eq)))

def box17503_13_gram622 : Tree 11 := .close 28 0x8051502121a0512021a992769184a97474a19781a251725184a0215075a871a851a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_13_gram622_checked : box17503_13_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram621_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram622_run (by decide +kernel)

private def box17503_13_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram621_right.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram623_run0 : Option (Grid 11) := box17503_13_gram623_run0Rows.map Grid.ofRows
private theorem box17503_13_gram623_run0_eq : (box17503_13_gram621_right.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031)) = box17503_13_gram623_run0 := by decide +kernel

private def box17503_13_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram623_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a8))).map Grid.toRows)
private def box17503_13_gram623_run8 : Option (Grid 11) := box17503_13_gram623_run8Rows.map Grid.ofRows
private theorem box17503_13_gram623_run8_eq : (box17503_13_gram623_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a8)) = box17503_13_gram623_run8 := by decide +kernel

private def box17503_13_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram623_run8.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a1))).map Grid.toRows)
private def box17503_13_gram623_run16 : Option (Grid 11) := box17503_13_gram623_run16Rows.map Grid.ofRows
private theorem box17503_13_gram623_run16_eq : (box17503_13_gram623_run8.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a1)) = box17503_13_gram623_run16 := by decide +kernel

private def box17503_13_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram623_run16.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0))).map Grid.toRows)
private def box17503_13_gram623_run24 : Option (Grid 11) := box17503_13_gram623_run24Rows.map Grid.ofRows
private theorem box17503_13_gram623_run24_eq : (box17503_13_gram623_run16.bind (run row17503Orientation.signs 8 0x4098905292a121a09276a2857285954397a19381a94182a0)) = box17503_13_gram623_run24 := by decide +kernel

private def box17503_13_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram623_run24.bind (run row17503Orientation.signs 4 0x4098905292a121a0))).map Grid.toRows)
private def box17503_13_gram623_run32 : Option (Grid 11) := box17503_13_gram623_run32Rows.map Grid.ofRows
private theorem box17503_13_gram623_run32_eq : (box17503_13_gram623_run24.bind (run row17503Orientation.signs 4 0x4098905292a121a0)) = box17503_13_gram623_run32 := by decide +kernel

private theorem box17503_13_gram623_run : box17503_13_gram621_right.bind (run row17503Orientation.signs 36 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031) = box17503_13_gram623_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031 box17503_13_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a8 box17503_13_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a1 box17503_13_gram623_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x4098905292a121a09276a2857285954397a19381a94182a0 box17503_13_gram623_run24_eq (box17503_13_gram623_run32_eq))))

def box17503_13_gram623 : Tree 11 := .close 36 0x4098905292a121a09276a2857285954397a19381a94182a0a285918340a19781938182a0918375a154a193814381a2519031215053a851a850a89184918384a1a3819381a0818031
private theorem box17503_13_gram623_checked : box17503_13_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram621_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram623_run (by decide +kernel)

def box17503_13_gram621 : Tree 11 := .split 13 0xa087708387a1745187a5918375a154a151a89384918484a1a081 1 8 (188213684013902) box17503_13_gram622 box17503_13_gram623
private theorem box17503_13_gram621_checked : box17503_13_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram615_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram621_run box17503_13_gram621_left_eq box17503_13_gram621_right_eq box17503_13_gram622_checked box17503_13_gram623_checked

def box17503_13_gram615 : Tree 11 := .split 2 0x438184a1 8 10 (-64079977208828) box17503_13_gram616 box17503_13_gram621
private theorem box17503_13_gram615_checked : box17503_13_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram614_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram615_run box17503_13_gram615_left_eq box17503_13_gram615_right_eq box17503_13_gram616_checked box17503_13_gram621_checked

private def box17503_13_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram614_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_13_gram624_run0 : Option (Grid 11) := box17503_13_gram624_run0Rows.map Grid.ofRows
private theorem box17503_13_gram624_run0_eq : (box17503_13_gram614_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_13_gram624_run0 := by decide +kernel

private theorem box17503_13_gram624_run : box17503_13_gram614_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_13_gram624_run0 :=
  box17503_13_gram624_run0_eq

private def box17503_13_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram624_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram624_left : Option (Grid 11) := box17503_13_gram624_leftRows.map Grid.ofRows
private theorem box17503_13_gram624_left_eq : splitChild? row17503Orientation.signs box17503_13_gram624_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram624_left := by decide +kernel

private def box17503_13_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram624_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram624_right : Option (Grid 11) := box17503_13_gram624_rightRows.map Grid.ofRows
private theorem box17503_13_gram624_right_eq : splitChild? row17503Orientation.signs box17503_13_gram624_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram624_right := by decide +kernel

private def box17503_13_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram624_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381))).map Grid.toRows)
private def box17503_13_gram625_run0 : Option (Grid 11) := box17503_13_gram625_run0Rows.map Grid.ofRows
private theorem box17503_13_gram625_run0_eq : (box17503_13_gram624_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381)) = box17503_13_gram625_run0 := by decide +kernel

private theorem box17503_13_gram625_run : box17503_13_gram624_left.bind (run row17503Orientation.signs 5 0x87a575a151a8a083a381) = box17503_13_gram625_run0 :=
  box17503_13_gram625_run0_eq

private def box17503_13_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram625_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram625_left : Option (Grid 11) := box17503_13_gram625_leftRows.map Grid.ofRows
private theorem box17503_13_gram625_left_eq : splitChild? row17503Orientation.signs box17503_13_gram625_run0 0 0 1 8 (188213684013902) false = box17503_13_gram625_left := by decide +kernel

private def box17503_13_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram625_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram625_right : Option (Grid 11) := box17503_13_gram625_rightRows.map Grid.ofRows
private theorem box17503_13_gram625_right_eq : splitChild? row17503Orientation.signs box17503_13_gram625_run0 0 0 1 8 (188213684013902) true = box17503_13_gram625_right := by decide +kernel

private def box17503_13_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram625_left.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a851a850a8918487a184a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram626_run0 : Option (Grid 11) := box17503_13_gram626_run0Rows.map Grid.ofRows
private theorem box17503_13_gram626_run0_eq : (box17503_13_gram625_left.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a851a850a8918487a184a1a381a0818031)) = box17503_13_gram626_run0 := by decide +kernel

private def box17503_13_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram626_run0.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a8))).map Grid.toRows)
private def box17503_13_gram626_run8 : Option (Grid 11) := box17503_13_gram626_run8Rows.map Grid.ofRows
private theorem box17503_13_gram626_run8_eq : (box17503_13_gram626_run0.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a8)) = box17503_13_gram626_run8 := by decide +kernel

private def box17503_13_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram626_run8.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a28591839381))).map Grid.toRows)
private def box17503_13_gram626_run16 : Option (Grid 11) := box17503_13_gram626_run16Rows.map Grid.ofRows
private theorem box17503_13_gram626_run16_eq : (box17503_13_gram626_run8.bind (run row17503Orientation.signs 8 0xa285938182a0a2859183938182a0a28591839381)) = box17503_13_gram626_run16 := by decide +kernel

private def box17503_13_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram626_run16.bind (run row17503Orientation.signs 2 0xa2859381))).map Grid.toRows)
private def box17503_13_gram626_run24 : Option (Grid 11) := box17503_13_gram626_run24Rows.map Grid.ofRows
private theorem box17503_13_gram626_run24_eq : (box17503_13_gram626_run16.bind (run row17503Orientation.signs 2 0xa2859381)) = box17503_13_gram626_run24 := by decide +kernel

private theorem box17503_13_gram626_run : box17503_13_gram625_left.bind (run row17503Orientation.signs 26 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a851a850a8918487a184a1a381a0818031) = box17503_13_gram626_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a851a850a8918487a184a1a381a0818031 box17503_13_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a8 box17503_13_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa285938182a0a2859183938182a0a28591839381 box17503_13_gram626_run16_eq (box17503_13_gram626_run24_eq)))

private def box17503_13_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram626_run24 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram626_left : Option (Grid 11) := box17503_13_gram626_leftRows.map Grid.ofRows
private theorem box17503_13_gram626_left_eq : splitChild? row17503Orientation.signs box17503_13_gram626_run24 0 0 1 10 (95024492582794) false = box17503_13_gram626_left := by decide +kernel

private def box17503_13_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram626_run24 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram626_right : Option (Grid 11) := box17503_13_gram626_rightRows.map Grid.ofRows
private theorem box17503_13_gram626_right_eq : splitChild? row17503Orientation.signs box17503_13_gram626_run24 0 0 1 10 (95024492582794) true = box17503_13_gram626_right := by decide +kernel

private def box17503_13_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram626_left.bind (run row17503Orientation.signs 8 0x976297a192a1a9817251a92121a051a8729692769785a28592859184954387a175a184a154a172a1a08182a021a0))).map Grid.toRows)
private def box17503_13_gram627_run0 : Option (Grid 11) := box17503_13_gram627_run0Rows.map Grid.ofRows
private theorem box17503_13_gram627_run0_eq : (box17503_13_gram626_left.bind (run row17503Orientation.signs 8 0x976297a192a1a9817251a92121a051a8729692769785a28592859184954387a175a184a154a172a1a08182a021a0)) = box17503_13_gram627_run0 := by decide +kernel

private def box17503_13_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram627_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a9817251a92121a051a8729692769785a285928591849543))).map Grid.toRows)
private def box17503_13_gram627_run8 : Option (Grid 11) := box17503_13_gram627_run8Rows.map Grid.ofRows
private theorem box17503_13_gram627_run8_eq : (box17503_13_gram627_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a9817251a92121a051a8729692769785a285928591849543)) = box17503_13_gram627_run8 := by decide +kernel

private def box17503_13_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram627_run8.bind (run row17503Orientation.signs 7 0x976297a192a1a9817251a92121a0))).map Grid.toRows)
private def box17503_13_gram627_run16 : Option (Grid 11) := box17503_13_gram627_run16Rows.map Grid.ofRows
private theorem box17503_13_gram627_run16_eq : (box17503_13_gram627_run8.bind (run row17503Orientation.signs 7 0x976297a192a1a9817251a92121a0)) = box17503_13_gram627_run16 := by decide +kernel

private theorem box17503_13_gram627_run : box17503_13_gram626_left.bind (run row17503Orientation.signs 23 0x976297a192a1a9817251a92121a051a8729692769785a28592859184954387a175a184a154a172a1a08182a021a0) = box17503_13_gram627_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x976297a192a1a9817251a92121a051a8729692769785a28592859184954387a175a184a154a172a1a08182a021a0 box17503_13_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a1a9817251a92121a051a8729692769785a285928591849543 box17503_13_gram627_run8_eq (box17503_13_gram627_run16_eq))

def box17503_13_gram627 : Tree 11 := .close 23 0x976297a192a1a9817251a92121a051a8729692769785a28592859184954387a175a184a154a172a1a08182a021a0
private theorem box17503_13_gram627_checked : box17503_13_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram626_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram627_run (by decide +kernel)

private def box17503_13_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram626_right.bind (run row17503Orientation.signs 8 0x92769285954397a1a9814381725182a021a09384918484a154a1))).map Grid.toRows)
private def box17503_13_gram628_run0 : Option (Grid 11) := box17503_13_gram628_run0Rows.map Grid.ofRows
private theorem box17503_13_gram628_run0_eq : (box17503_13_gram626_right.bind (run row17503Orientation.signs 8 0x92769285954397a1a9814381725182a021a09384918484a154a1)) = box17503_13_gram628_run0 := by decide +kernel

private def box17503_13_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram628_run0.bind (run row17503Orientation.signs 5 0x92769285954397a1a981))).map Grid.toRows)
private def box17503_13_gram628_run8 : Option (Grid 11) := box17503_13_gram628_run8Rows.map Grid.ofRows
private theorem box17503_13_gram628_run8_eq : (box17503_13_gram628_run0.bind (run row17503Orientation.signs 5 0x92769285954397a1a981)) = box17503_13_gram628_run8 := by decide +kernel

private theorem box17503_13_gram628_run : box17503_13_gram626_right.bind (run row17503Orientation.signs 13 0x92769285954397a1a9814381725182a021a09384918484a154a1) = box17503_13_gram628_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x92769285954397a1a9814381725182a021a09384918484a154a1 box17503_13_gram628_run0_eq (box17503_13_gram628_run8_eq)

def box17503_13_gram628 : Tree 11 := .close 13 0x92769285954397a1a9814381725182a021a09384918484a154a1
private theorem box17503_13_gram628_checked : box17503_13_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram626_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram628_run (by decide +kernel)

def box17503_13_gram626 : Tree 11 := .split 26 0xa285938182a0a2859183938182a0a2859183938182a091839381a2514381215075a853a851a850a8918487a184a1a381a0818031 1 10 (95024492582794) box17503_13_gram627 box17503_13_gram628
private theorem box17503_13_gram626_checked : box17503_13_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram625_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram626_run box17503_13_gram626_left_eq box17503_13_gram626_right_eq box17503_13_gram627_checked box17503_13_gram628_checked

private def box17503_13_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram625_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251215091a851a850a8a0818031))).map Grid.toRows)
private def box17503_13_gram629_run0 : Option (Grid 11) := box17503_13_gram629_run0Rows.map Grid.ofRows
private theorem box17503_13_gram629_run0_eq : (box17503_13_gram625_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251215091a851a850a8a0818031)) = box17503_13_gram629_run0 := by decide +kernel

private def box17503_13_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram629_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a251))).map Grid.toRows)
private def box17503_13_gram629_run8 : Option (Grid 11) := box17503_13_gram629_run8Rows.map Grid.ofRows
private theorem box17503_13_gram629_run8_eq : (box17503_13_gram629_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a251)) = box17503_13_gram629_run8 := by decide +kernel

private def box17503_13_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram629_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a285))).map Grid.toRows)
private def box17503_13_gram629_run16 : Option (Grid 11) := box17503_13_gram629_run16Rows.map Grid.ofRows
private theorem box17503_13_gram629_run16_eq : (box17503_13_gram629_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25121a0a285)) = box17503_13_gram629_run16 := by decide +kernel

private def box17503_13_gram629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram629_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_13_gram629_run24 : Option (Grid 11) := box17503_13_gram629_run24Rows.map Grid.ofRows
private theorem box17503_13_gram629_run24_eq : (box17503_13_gram629_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_13_gram629_run24 := by decide +kernel

private theorem box17503_13_gram629_run : box17503_13_gram625_right.bind (run row17503Orientation.signs 27 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251215091a851a850a8a0818031) = box17503_13_gram629_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251215091a851a850a8a0818031 box17503_13_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a251 box17503_13_gram629_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a25121a0a285 box17503_13_gram629_run16_eq (box17503_13_gram629_run24_eq)))

private def box17503_13_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram629_run24 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram629_left : Option (Grid 11) := box17503_13_gram629_leftRows.map Grid.ofRows
private theorem box17503_13_gram629_left_eq : splitChild? row17503Orientation.signs box17503_13_gram629_run24 0 0 1 10 (95024492582794) false = box17503_13_gram629_left := by decide +kernel

private def box17503_13_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram629_run24 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram629_right : Option (Grid 11) := box17503_13_gram629_rightRows.map Grid.ofRows
private theorem box17503_13_gram629_right_eq : splitChild? row17503Orientation.signs box17503_13_gram629_run24 0 0 1 10 (95024492582794) true = box17503_13_gram629_right := by decide +kernel

private def box17503_13_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram629_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a051a8a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_13_gram630_run0 : Option (Grid 11) := box17503_13_gram630_run0Rows.map Grid.ofRows
private theorem box17503_13_gram630_run0_eq : (box17503_13_gram629_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a021a051a8a285918475a184a1a08182a0)) = box17503_13_gram630_run0 := by decide +kernel

private def box17503_13_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram630_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a0))).map Grid.toRows)
private def box17503_13_gram630_run8 : Option (Grid 11) := box17503_13_gram630_run8Rows.map Grid.ofRows
private theorem box17503_13_gram630_run8_eq : (box17503_13_gram630_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1a2517251a94182a0)) = box17503_13_gram630_run8 := by decide +kernel

private def box17503_13_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram630_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_13_gram630_run16 : Option (Grid 11) := box17503_13_gram630_run16Rows.map Grid.ofRows
private theorem box17503_13_gram630_run16_eq : (box17503_13_gram630_run8.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_13_gram630_run16 := by decide +kernel

private theorem box17503_13_gram630_run : box17503_13_gram629_left.bind (run row17503Orientation.signs 20 0x21a7219772969276a285976297a192a1a2517251a94182a021a051a8a285918475a184a1a08182a0) = box17503_13_gram630_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a285976297a192a1a2517251a94182a021a051a8a285918475a184a1a08182a0 box17503_13_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a285976297a192a1a2517251a94182a0 box17503_13_gram630_run8_eq (box17503_13_gram630_run16_eq))

def box17503_13_gram630 : Tree 11 := .close 20 0x21a7219772969276a285976297a192a1a2517251a94182a021a051a8a285918475a184a1a08182a0
private theorem box17503_13_gram630_checked : box17503_13_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram629_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram630_run (by decide +kernel)

private def box17503_13_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram629_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a091a851a850a8a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_13_gram631_run0 : Option (Grid 11) := box17503_13_gram631_run0Rows.map Grid.ofRows
private theorem box17503_13_gram631_run0_eq : (box17503_13_gram629_right.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a091a851a850a8a285918475a184a1a08182a0)) = box17503_13_gram631_run0 := by decide +kernel

private def box17503_13_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram631_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_13_gram631_run8 : Option (Grid 11) := box17503_13_gram631_run8Rows.map Grid.ofRows
private theorem box17503_13_gram631_run8_eq : (box17503_13_gram631_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a2517251a94121a091a8)) = box17503_13_gram631_run8 := by decide +kernel

private def box17503_13_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram631_run8.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_13_gram631_run16 : Option (Grid 11) := box17503_13_gram631_run16Rows.map Grid.ofRows
private theorem box17503_13_gram631_run16_eq : (box17503_13_gram631_run8.bind (run row17503Orientation.signs 1 0x5120)) = box17503_13_gram631_run16 := by decide +kernel

private theorem box17503_13_gram631_run : box17503_13_gram629_right.bind (run row17503Orientation.signs 17 0x512021a9927697a1a2517251a94121a091a851a850a8a285918475a184a1a08182a0) = box17503_13_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x512021a9927697a1a2517251a94121a091a851a850a8a285918475a184a1a08182a0 box17503_13_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a1a2517251a94121a091a8 box17503_13_gram631_run8_eq (box17503_13_gram631_run16_eq))

def box17503_13_gram631 : Tree 11 := .close 17 0x512021a9927697a1a2517251a94121a091a851a850a8a285918475a184a1a08182a0
private theorem box17503_13_gram631_checked : box17503_13_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram629_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram631_run (by decide +kernel)

def box17503_13_gram629 : Tree 11 := .split 27 0xa28582a0a28582a0a28582a0a28582a0a25121a0a28582a0a25121a0a25121a0a25121a0a25121a0a251215091a851a850a8a0818031 1 10 (95024492582794) box17503_13_gram630 box17503_13_gram631
private theorem box17503_13_gram629_checked : box17503_13_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram625_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram629_run box17503_13_gram629_left_eq box17503_13_gram629_right_eq box17503_13_gram630_checked box17503_13_gram631_checked

def box17503_13_gram625 : Tree 11 := .split 5 0x87a575a151a8a083a381 1 8 (188213684013902) box17503_13_gram626 box17503_13_gram629
private theorem box17503_13_gram625_checked : box17503_13_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram625_run box17503_13_gram625_left_eq box17503_13_gram625_right_eq box17503_13_gram626_checked box17503_13_gram629_checked

private def box17503_13_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram624_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8))).map Grid.toRows)
private def box17503_13_gram632_run0 : Option (Grid 11) := box17503_13_gram632_run0Rows.map Grid.ofRows
private theorem box17503_13_gram632_run0_eq : (box17503_13_gram624_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8)) = box17503_13_gram632_run0 := by decide +kernel

private theorem box17503_13_gram632_run : box17503_13_gram624_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8) = box17503_13_gram632_run0 :=
  box17503_13_gram632_run0_eq

private def box17503_13_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram632_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram632_left : Option (Grid 11) := box17503_13_gram632_leftRows.map Grid.ofRows
private theorem box17503_13_gram632_left_eq : splitChild? row17503Orientation.signs box17503_13_gram632_run0 0 0 1 8 (188213684013902) false = box17503_13_gram632_left := by decide +kernel

private def box17503_13_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram632_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram632_right : Option (Grid 11) := box17503_13_gram632_rightRows.map Grid.ofRows
private theorem box17503_13_gram632_right_eq : splitChild? row17503Orientation.signs box17503_13_gram632_run0 0 0 1 8 (188213684013902) true = box17503_13_gram632_right := by decide +kernel

private def box17503_13_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram632_left.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a08791849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram633_run0 : Option (Grid 11) := box17503_13_gram633_run0Rows.map Grid.ofRows
private theorem box17503_13_gram633_run0_eq : (box17503_13_gram632_left.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a08791849183708387a184a1a3819381a0818031)) = box17503_13_gram633_run0 := by decide +kernel

private def box17503_13_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram633_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a0879184))).map Grid.toRows)
private def box17503_13_gram633_run8 : Option (Grid 11) := box17503_13_gram633_run8Rows.map Grid.ofRows
private theorem box17503_13_gram633_run8_eq : (box17503_13_gram633_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a0879184)) = box17503_13_gram633_run8 := by decide +kernel

private def box17503_13_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram633_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381))).map Grid.toRows)
private def box17503_13_gram633_run16 : Option (Grid 11) := box17503_13_gram633_run16Rows.map Grid.ofRows
private theorem box17503_13_gram633_run16_eq : (box17503_13_gram633_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381)) = box17503_13_gram633_run16 := by decide +kernel

private def box17503_13_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram633_run16.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a28591839781))).map Grid.toRows)
private def box17503_13_gram633_run24 : Option (Grid 11) := box17503_13_gram633_run24Rows.map Grid.ofRows
private theorem box17503_13_gram633_run24_eq : (box17503_13_gram633_run16.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a28592857285954397a1a94182a0a28591839781)) = box17503_13_gram633_run24 := by decide +kernel

private def box17503_13_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram633_run24.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a2859285))).map Grid.toRows)
private def box17503_13_gram633_run32 : Option (Grid 11) := box17503_13_gram633_run32Rows.map Grid.ofRows
private theorem box17503_13_gram633_run32_eq : (box17503_13_gram633_run24.bind (run row17503Orientation.signs 8 0x934242a12130321021a942989276a2859285)) = box17503_13_gram633_run32 := by decide +kernel

private def box17503_13_gram633_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram633_run32.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_13_gram633_run40 : Option (Grid 11) := box17503_13_gram633_run40Rows.map Grid.ofRows
private theorem box17503_13_gram633_run40_eq : (box17503_13_gram633_run32.bind (run row17503Orientation.signs 1 0x9342)) = box17503_13_gram633_run40 := by decide +kernel

private theorem box17503_13_gram633_run : box17503_13_gram632_left.bind (run row17503Orientation.signs 41 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a08791849183708387a184a1a3819381a0818031) = box17503_13_gram633_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a08791849183708387a184a1a3819381a0818031 box17503_13_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a0879184 box17503_13_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381 box17503_13_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x934242a12130321021a942989276a28592857285954397a1a94182a0a28591839781 box17503_13_gram633_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x934242a12130321021a942989276a2859285 box17503_13_gram633_run32_eq (box17503_13_gram633_run40_eq)))))

def box17503_13_gram633 : Tree 11 := .close 41 0x934242a12130321021a942989276a28592857285954397a1a94182a0a285918397819381425182a0918375a154a193814381a251215075a853a851a850a8a08791849183708387a184a1a3819381a0818031
private theorem box17503_13_gram633_checked : box17503_13_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram632_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram633_run (by decide +kernel)

private def box17503_13_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram632_right.bind (run row17503Orientation.signs 8 0x91839381918393814381903191a851a89384918484a143818031))).map Grid.toRows)
private def box17503_13_gram634_run0 : Option (Grid 11) := box17503_13_gram634_run0Rows.map Grid.ofRows
private theorem box17503_13_gram634_run0_eq : (box17503_13_gram632_right.bind (run row17503Orientation.signs 8 0x91839381918393814381903191a851a89384918484a143818031)) = box17503_13_gram634_run0 := by decide +kernel

private def box17503_13_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram634_run0.bind (run row17503Orientation.signs 5 0x91839381918393814381))).map Grid.toRows)
private def box17503_13_gram634_run8 : Option (Grid 11) := box17503_13_gram634_run8Rows.map Grid.ofRows
private theorem box17503_13_gram634_run8_eq : (box17503_13_gram634_run0.bind (run row17503Orientation.signs 5 0x91839381918393814381)) = box17503_13_gram634_run8 := by decide +kernel

private theorem box17503_13_gram634_run : box17503_13_gram632_right.bind (run row17503Orientation.signs 13 0x91839381918393814381903191a851a89384918484a143818031) = box17503_13_gram634_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91839381918393814381903191a851a89384918484a143818031 box17503_13_gram634_run0_eq (box17503_13_gram634_run8_eq)

private def box17503_13_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram634_run8 0 0 1 10 (95024492582794) false).map Grid.toRows)
private def box17503_13_gram634_left : Option (Grid 11) := box17503_13_gram634_leftRows.map Grid.ofRows
private theorem box17503_13_gram634_left_eq : splitChild? row17503Orientation.signs box17503_13_gram634_run8 0 0 1 10 (95024492582794) false = box17503_13_gram634_left := by decide +kernel

private def box17503_13_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram634_run8 0 0 1 10 (95024492582794) true).map Grid.toRows)
private def box17503_13_gram634_right : Option (Grid 11) := box17503_13_gram634_rightRows.map Grid.ofRows
private theorem box17503_13_gram634_right_eq : splitChild? row17503Orientation.signs box17503_13_gram634_run8 0 0 1 10 (95024492582794) true = box17503_13_gram634_right := by decide +kernel

private def box17503_13_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram634_left.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a891849084918375a184a140a1a3819381a081))).map Grid.toRows)
private def box17503_13_gram635_run0 : Option (Grid 11) := box17503_13_gram635_run0Rows.map Grid.ofRows
private theorem box17503_13_gram635_run0_eq : (box17503_13_gram634_left.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a891849084918375a184a140a1a3819381a081)) = box17503_13_gram635_run0 := by decide +kernel

private def box17503_13_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram635_run0.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a89184))).map Grid.toRows)
private def box17503_13_gram635_run8 : Option (Grid 11) := box17503_13_gram635_run8Rows.map Grid.ofRows
private theorem box17503_13_gram635_run8_eq : (box17503_13_gram635_run0.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a89184)) = box17503_13_gram635_run8 := by decide +kernel

private def box17503_13_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram635_run8.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381))).map Grid.toRows)
private def box17503_13_gram635_run16 : Option (Grid 11) := box17503_13_gram635_run16Rows.map Grid.ofRows
private theorem box17503_13_gram635_run16_eq : (box17503_13_gram635_run8.bind (run row17503Orientation.signs 8 0x905292a1a2512130321021a99276954397a154a193814381)) = box17503_13_gram635_run16 := by decide +kernel

private def box17503_13_gram635_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram635_run16.bind (run row17503Orientation.signs 4 0x905292a1a2512130))).map Grid.toRows)
private def box17503_13_gram635_run24 : Option (Grid 11) := box17503_13_gram635_run24Rows.map Grid.ofRows
private theorem box17503_13_gram635_run24_eq : (box17503_13_gram635_run16.bind (run row17503Orientation.signs 4 0x905292a1a2512130)) = box17503_13_gram635_run24 := by decide +kernel

private theorem box17503_13_gram635_run : box17503_13_gram634_left.bind (run row17503Orientation.signs 28 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a891849084918375a184a140a1a3819381a081) = box17503_13_gram635_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a891849084918375a184a140a1a3819381a081 box17503_13_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a89184 box17503_13_gram635_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a2512130321021a99276954397a154a193814381 box17503_13_gram635_run16_eq (box17503_13_gram635_run24_eq)))

def box17503_13_gram635 : Tree 11 := .close 28 0x905292a1a2512130321021a99276954397a154a193814381a2517251a941215053a851a850a891849084918375a184a140a1a3819381a081
private theorem box17503_13_gram635_checked : box17503_13_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram634_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram635_run (by decide +kernel)

private def box17503_13_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram634_right.bind (run row17503Orientation.signs 8 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a850a89384918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram636_run0 : Option (Grid 11) := box17503_13_gram636_run0Rows.map Grid.ofRows
private theorem box17503_13_gram636_run0_eq : (box17503_13_gram634_right.bind (run row17503Orientation.signs 8 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a850a89384918484a140a1a381a081a941)) = box17503_13_gram636_run0 := by decide +kernel

private def box17503_13_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram636_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a8))).map Grid.toRows)
private def box17503_13_gram636_run8 : Option (Grid 11) := box17503_13_gram636_run8Rows.map Grid.ofRows
private theorem box17503_13_gram636_run8_eq : (box17503_13_gram636_run0.bind (run row17503Orientation.signs 8 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a8)) = box17503_13_gram636_run8 := by decide +kernel

private def box17503_13_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram636_run8.bind (run row17503Orientation.signs 7 0x4098905292a121a09276954397a1))).map Grid.toRows)
private def box17503_13_gram636_run16 : Option (Grid 11) := box17503_13_gram636_run16Rows.map Grid.ofRows
private theorem box17503_13_gram636_run16_eq : (box17503_13_gram636_run8.bind (run row17503Orientation.signs 7 0x4098905292a121a09276954397a1)) = box17503_13_gram636_run16 := by decide +kernel

private theorem box17503_13_gram636_run : box17503_13_gram634_right.bind (run row17503Orientation.signs 23 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a850a89384918484a140a1a381a081a941) = box17503_13_gram636_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a850a89384918484a140a1a381a081a941 box17503_13_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a8 box17503_13_gram636_run8_eq (box17503_13_gram636_run16_eq))

def box17503_13_gram636 : Tree 11 := .close 23 0x4098905292a121a09276954397a154a1a2517251a941215093a853a851a850a89384918484a140a1a381a081a941
private theorem box17503_13_gram636_checked : box17503_13_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram634_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram636_run (by decide +kernel)

def box17503_13_gram634 : Tree 11 := .split 13 0x91839381918393814381903191a851a89384918484a143818031 1 10 (95024492582794) box17503_13_gram635 box17503_13_gram636
private theorem box17503_13_gram634_checked : box17503_13_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram632_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram634_run box17503_13_gram634_left_eq box17503_13_gram634_right_eq box17503_13_gram635_checked box17503_13_gram636_checked

def box17503_13_gram632 : Tree 11 := .split 6 0xa087708387a187a575a151a8 1 8 (188213684013902) box17503_13_gram633 box17503_13_gram634
private theorem box17503_13_gram632_checked : box17503_13_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram632_run box17503_13_gram632_left_eq box17503_13_gram632_right_eq box17503_13_gram633_checked box17503_13_gram634_checked

def box17503_13_gram624 : Tree 11 := .split 1 0x51a4 8 10 (-64079977208828) box17503_13_gram625 box17503_13_gram632
private theorem box17503_13_gram624_checked : box17503_13_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram614_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram624_run box17503_13_gram624_left_eq box17503_13_gram624_right_eq box17503_13_gram625_checked box17503_13_gram632_checked

def box17503_13_gram614 : Tree 11 := .split 1 0x8431 1 10 (88835589508000) box17503_13_gram615 box17503_13_gram624
private theorem box17503_13_gram614_checked : box17503_13_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram606_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram614_run box17503_13_gram614_left_eq box17503_13_gram614_right_eq box17503_13_gram615_checked box17503_13_gram624_checked

def box17503_13_gram606 : Tree 11 := .split 0 0x0 1 8 (176191523173517) box17503_13_gram607 box17503_13_gram614
theorem box17503_13_gram606_checked : box17503_13_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram562_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram606_run box17503_13_gram606_left_eq box17503_13_gram606_right_eq box17503_13_gram607_checked box17503_13_gram614_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
